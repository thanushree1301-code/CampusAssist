/*
 * CampusAssist - Campus Management System (Data Structures Group Project)
 * Language : C (works in Dev-C++ / MinGW gcc; save & compile as a .c file)
 *
 * DATA STRUCTURE CHOICES
 *  Students     : AVL tree keyed by student ID   -> search/insert/delete O(log n)
 *  Books        : Hash table (chaining) keyed by book ID -> search O(1) average
 *  Borrowing    : Singly linked list of (student, book, date) records
 *  Reservations : One FIFO queue (linked list) per book -> fair order, O(1) enqueue/dequeue
 *  Complaints   : Dynamic array (storage) + binary min-heap (priority, submission no.)
 *                 -> next complaint in O(log n); ties broken by submission order
 *  Sorting      : Merge sort on arrays of pointers (O(n log n), stable)
 *  Persistence  : Plain text files (pipe separated) in the program's folder
 */

#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <ctype.h>
#include <time.h>

#define NAME_LEN   50
#define DEPT_LEN   30
#define TITLE_LEN  80
#define AUTHOR_LEN 50
#define DESC_LEN   150
#define HASH_SIZE  1009
#define MAX_BORROW 3
#define ADMIN_PASS "admin123"

#define F_STUDENTS   "students.txt"
#define F_BOOKS      "books.txt"
#define F_BORROWS    "borrows.txt"
#define F_RESERVE    "reservations.txt"
#define F_COMPLAINTS "complaints.txt"

/* complaint priorities: smaller number = more urgent */
enum { P_CRITICAL = 1, P_HIGH, P_MEDIUM, P_LOW };
/* complaint status */
enum { S_PENDING = 1, S_INPROGRESS, S_RESOLVED };

static const char *PRIO_NAME[]   = { "", "Critical", "High", "Medium", "Low" };
static const char *STATUS_NAME[] = { "", "Pending", "In Progress", "Resolved" };
static const char *CATEGORY[]    = { "", "Classroom", "Electrical", "Water Supply",
                                     "Laboratory", "Library", "Other" };

/* ------------------------------ structures ------------------------------ */
typedef struct Student {
    int id;
    char name[NAME_LEN];
    char dept[DEPT_LEN];
    float cgpa;
    int borrowed;                 /* number of books currently held */
    int height;
    struct Student *left, *right;
} Student;

typedef struct Resv {
    int studentId;
    long when;
    struct Resv *next;
} Resv;

typedef struct Book {
    int id;
    char title[TITLE_LEN];
    char author[AUTHOR_LEN];
    int total, avail;
    Resv *front, *rear;           /* waiting-list queue */
    struct Book *next;            /* hash chain */
} Book;

typedef struct Borrow {
    int studentId, bookId;
    long issued;
    struct Borrow *next;
} Borrow;

typedef struct Complaint {
    int id;
    int studentId;
    int category;
    int priority;
    int status;
    long created;
    int inHeap;
    char desc[DESC_LEN];
} Complaint;

/* ------------------------------- globals -------------------------------- */
static Student *root = NULL;
static Book *table[HASH_SIZE];
static Borrow *borrows = NULL;
static Complaint *comps = NULL;
static int ncomps = 0, capcomps = 0;
static int *heap = NULL;
static int hsize = 0, hcap = 0;

static void saveAll(void);

/* ---------------------------- input utilities --------------------------- */
static void readLine(const char *prompt, char *buf, int size)
{
    int len, c, i;
    for (;;) {
        printf("%s", prompt);
        if (!fgets(buf, size, stdin)) {
            saveAll();
            printf("\nInput closed. Data saved. Bye.\n");
            exit(0);
        }
        len = (int)strlen(buf);
        if (len > 0 && buf[len - 1] == '\n') {
            buf[--len] = '\0';
        } else {
            while ((c = getchar()) != '\n' && c != EOF) { }   /* drain */
        }
        for (i = 0; i < len; i++) if (buf[i] == '|') buf[i] = '/';
        /* trim leading spaces */
        i = 0;
        while (buf[i] == ' ' || buf[i] == '\t') i++;
        if (i > 0) memmove(buf, buf + i, strlen(buf + i) + 1);
        /* trim trailing spaces */
        len = (int)strlen(buf);
        while (len > 0 && (buf[len - 1] == ' ' || buf[len - 1] == '\t')) buf[--len] = '\0';
        return;
    }
}

static void readNonEmpty(const char *prompt, char *buf, int size)
{
    for (;;) {
        readLine(prompt, buf, size);
        if (buf[0] != '\0') return;
        printf("  Input cannot be empty.\n");
    }
}

static int readInt(const char *prompt)
{
    char tmp[40], *end;
    long v;
    for (;;) {
        readLine(prompt, tmp, sizeof tmp);
        v = strtol(tmp, &end, 10);
        if (tmp[0] != '\0' && *end == '\0') return (int)v;
        printf("  Please enter a valid whole number.\n");
    }
}

static int readIntRange(const char *prompt, int lo, int hi)
{
    int v;
    for (;;) {
        v = readInt(prompt);
        if (v >= lo && v <= hi) return v;
        printf("  Enter a value between %d and %d.\n", lo, hi);
    }
}

static float readCgpa(const char *prompt)
{
    char tmp[40], *end;
    double v;
    for (;;) {
        readLine(prompt, tmp, sizeof tmp);
        v = strtod(tmp, &end);
        if (tmp[0] != '\0' && *end == '\0' && v >= 0.0 && v <= 10.0) return (float)v;
        printf("  Enter CGPA between 0.0 and 10.0.\n");
    }
}

static void pause_(void)
{
    char t[10];
    readLine("\nPress Enter to continue...", t, sizeof t);
}

static void fmtDate(long t, char *out)
{
    time_t tt = (time_t)t;
    struct tm *tmv = localtime(&tt);
    if (tmv) strftime(out, 20, "%d-%m-%Y", tmv);
    else strcpy(out, "--");
}

static int ciContains(const char *hay, const char *needle)
{
    int n = (int)strlen(needle), h = (int)strlen(hay), i, j;
    if (n == 0) return 1;
    for (i = 0; i + n <= h; i++) {
        for (j = 0; j < n; j++)
            if (tolower((unsigned char)hay[i + j]) != tolower((unsigned char)needle[j])) break;
        if (j == n) return 1;
    }
    return 0;
}

static void copyStr(char *dst, const char *src, int size)
{
    strncpy(dst, src, size - 1);
    dst[size - 1] = '\0';
}

/* ============================ AVL TREE (students) ======================== */
static int ht(Student *n) { return n ? n->height : 0; }

static void upd(Student *n)
{
    int a = ht(n->left), b = ht(n->right);
    n->height = 1 + (a > b ? a : b);
}

static Student *rotR(Student *y)
{
    Student *x = y->left;
    y->left = x->right;
    x->right = y;
    upd(y); upd(x);
    return x;
}

static Student *rotL(Student *x)
{
    Student *y = x->right;
    x->right = y->left;
    y->left = x;
    upd(x); upd(y);
    return y;
}

static Student *balanceNode(Student *n)
{
    int b;
    upd(n);
    b = ht(n->left) - ht(n->right);
    if (b > 1) {
        if (ht(n->left->left) < ht(n->left->right)) n->left = rotL(n->left);
        return rotR(n);
    }
    if (b < -1) {
        if (ht(n->right->right) < ht(n->right->left)) n->right = rotR(n->right);
        return rotL(n);
    }
    return n;
}

static Student *avlInsert(Student *r, Student *node)
{
    if (!r) return node;
    if (node->id < r->id) r->left = avlInsert(r->left, node);
    else r->right = avlInsert(r->right, node);
    return balanceNode(r);
}

static Student *avlFind(Student *r, int id)
{
    while (r) {
        if (id == r->id) return r;
        r = (id < r->id) ? r->left : r->right;
    }
    return NULL;
}

static Student *avlDelete(Student *r, int id)
{
    Student *t, *m;
    if (!r) return NULL;
    if (id < r->id) r->left = avlDelete(r->left, id);
    else if (id > r->id) r->right = avlDelete(r->right, id);
    else {
        if (!r->left || !r->right) {
            t = r->left ? r->left : r->right;
            free(r);
            return t;
        }
        m = r->right;
        while (m->left) m = m->left;
        r->id = m->id;
        strcpy(r->name, m->name);
        strcpy(r->dept, m->dept);
        r->cgpa = m->cgpa;
        r->borrowed = m->borrowed;
        r->right = avlDelete(r->right, m->id);
    }
    return balanceNode(r);
}

static int countStudents(Student *r)
{
    return r ? 1 + countStudents(r->left) + countStudents(r->right) : 0;
}

static void fillStudents(Student *r, Student **arr, int *k)
{
    if (!r) return;
    fillStudents(r->left, arr, k);
    arr[(*k)++] = r;
    fillStudents(r->right, arr, k);
}

static void freeTree(Student *r)
{
    if (!r) return;
    freeTree(r->left);
    freeTree(r->right);
    free(r);
}

static Student *newStudent(int id, const char *name, const char *dept, float cgpa)
{
    Student *s = (Student *)calloc(1, sizeof(Student));
    if (!s) { printf("Out of memory!\n"); exit(1); }
    s->id = id;
    copyStr(s->name, name, NAME_LEN);
    copyStr(s->dept, dept, DEPT_LEN);
    s->cgpa = cgpa;
    s->height = 1;
    return s;
}

/* ====================== HASH TABLE (books, by ID) ======================== */
static int hashId(int id, int size) { return (id < 0 ? -id : id) % size; }

static Book *hashFind(Book **tab, int size, int id)
{
    Book *b = tab[hashId(id, size)];
    while (b) {
        if (b->id == id) return b;
        b = b->next;
    }
    return NULL;
}

static void hashInsert(Book **tab, int size, Book *b)
{
    int h = hashId(b->id, size);
    b->next = tab[h];
    tab[h] = b;
}

static void hashRemove(Book **tab, int size, int id)
{
    int h = hashId(id, size);
    Book *cur = tab[h], *prev = NULL;
    while (cur) {
        if (cur->id == id) {
            if (prev) prev->next = cur->next; else tab[h] = cur->next;
            return;
        }
        prev = cur;
        cur = cur->next;
    }
}

static Book *newBook(int id, const char *title, const char *author, int total, int avail)
{
    Book *b = (Book *)calloc(1, sizeof(Book));
    if (!b) { printf("Out of memory!\n"); exit(1); }
    b->id = id;
    copyStr(b->title, title, TITLE_LEN);
    copyStr(b->author, author, AUTHOR_LEN);
    b->total = total;
    b->avail = avail;
    return b;
}

static Book *findBook(int id) { return hashFind(table, HASH_SIZE, id); }

static int countBooks(void)
{
    int i, c = 0;
    Book *b;
    for (i = 0; i < HASH_SIZE; i++)
        for (b = table[i]; b; b = b->next) c++;
    return c;
}

static int collectBooks(Book **arr)
{
    int i, k = 0;
    Book *b;
    for (i = 0; i < HASH_SIZE; i++)
        for (b = table[i]; b; b = b->next) arr[k++] = b;
    return k;
}

/* ===================== MERGE SORT (array of pointers) ==================== */
typedef int (*Cmp)(const void *, const void *);

static void mergeSort(void **a, void **tmp, int lo, int hi, Cmp cmp)
{
    int mid, i, j, k;
    if (hi - lo < 1) return;
    mid = (lo + hi) / 2;
    mergeSort(a, tmp, lo, mid, cmp);
    mergeSort(a, tmp, mid + 1, hi, cmp);
    i = lo; j = mid + 1; k = lo;
    while (i <= mid && j <= hi) {
        if (cmp(&a[i], &a[j]) <= 0) tmp[k++] = a[i++];
        else tmp[k++] = a[j++];
    }
    while (i <= mid) tmp[k++] = a[i++];
    while (j <= hi) tmp[k++] = a[j++];
    for (k = lo; k <= hi; k++) a[k] = tmp[k];
}

static void sortPtrs(void **a, int n, Cmp cmp)
{
    void **tmp;
    if (n < 2) return;
    tmp = (void **)malloc(n * sizeof(void *));
    if (!tmp) { printf("Out of memory!\n"); exit(1); }
    mergeSort(a, tmp, 0, n - 1, cmp);
    free(tmp);
}

static void insertionSort(void **a, int n, Cmp cmp)
{
    int i, j;
    void *key;
    for (i = 1; i < n; i++) {
        key = a[i];
        j = i - 1;
        while (j >= 0 && cmp(&a[j], &key) > 0) { a[j + 1] = a[j]; j--; }
        a[j + 1] = key;
    }
}

/* comparators (receive pointers to array elements) */
static int cmpStuName(const void *x, const void *y)
{
    const Student *a = *(Student *const *)x, *b = *(Student *const *)y;
    int r = strcmp(a->name, b->name);
    return r ? r : (a->id - b->id);
}
static int cmpStuDept(const void *x, const void *y)
{
    const Student *a = *(Student *const *)x, *b = *(Student *const *)y;
    int r = strcmp(a->dept, b->dept);
    if (r) return r;
    return strcmp(a->name, b->name);
}
static int cmpStuCgpa(const void *x, const void *y)   /* highest first */
{
    const Student *a = *(Student *const *)x, *b = *(Student *const *)y;
    if (a->cgpa > b->cgpa) return -1;
    if (a->cgpa < b->cgpa) return 1;
    return a->id - b->id;
}
static int cmpBookTitle(const void *x, const void *y)
{
    const Book *a = *(Book *const *)x, *b = *(Book *const *)y;
    int r = strcmp(a->title, b->title);
    return r ? r : (a->id - b->id);
}
static int cmpCompPrio(const void *x, const void *y)  /* priority, then submission */
{
    int a = *(const int *)x, b = *(const int *)y;
    if (comps[a].priority != comps[b].priority) return comps[a].priority - comps[b].priority;
    return a - b;
}
static int cmpCompStatus(const void *x, const void *y)
{
    int a = *(const int *)x, b = *(const int *)y;
    if (comps[a].status != comps[b].status) return comps[a].status - comps[b].status;
    return cmpCompPrio(x, y);
}

/* ------------------------ printing helpers ------------------------------ */
static void printStudentHeader(void)
{
    printf("\n%-8s %-25s %-18s %-6s %-8s\n", "ID", "Name", "Department", "CGPA", "Books");
    printf("-----------------------------------------------------------------\n");
}
static void printStudent(const Student *s)
{
    printf("%-8d %-25.25s %-18.18s %-6.2f %-8d\n", s->id, s->name, s->dept, s->cgpa, s->borrowed);
}
static void printBookHeader(void)
{
    printf("\n%-6s %-30s %-20s %-6s %-6s %-8s\n", "ID", "Title", "Author", "Total", "Avail", "Waiting");
    printf("---------------------------------------------------------------------------------\n");
}
static int queueLen(const Book *b)
{
    int n = 0;
    const Resv *r;
    for (r = b->front; r; r = r->next) n++;
    return n;
}
static void printBook(const Book *b)
{
    printf("%-6d %-30.30s %-20.20s %-6d %-6d %-8d\n", b->id, b->title, b->author,
           b->total, b->avail, queueLen(b));
}
static void printComplaint(const Complaint *c)
{
    char d[20];
    fmtDate(c->created, d);
    printf("#%-4d | Student %-6d | %-12s | %-8s | %-11s | %s\n", c->id, c->studentId,
           CATEGORY[c->category], PRIO_NAME[c->priority], STATUS_NAME[c->status], d);
    printf("       %s\n", c->desc);
}

/* =========================== STUDENT MODULE ============================== */
static void addStudent(void)
{
    int id;
    char name[NAME_LEN], dept[DEPT_LEN];
    float cg;
    id = readInt("Student ID (positive number): ");
    if (id <= 0) { printf("  ID must be positive.\n"); return; }
    if (avlFind(root, id)) { printf("  A student with ID %d already exists.\n", id); return; }
    readNonEmpty("Name: ", name, sizeof name);
    readNonEmpty("Department: ", dept, sizeof dept);
    cg = readCgpa("CGPA (0-10): ");
    root = avlInsert(root, newStudent(id, name, dept, cg));
    printf("  Student registered.\n");
    saveAll();
}

static void updateStudent(void)
{
    int id;
    char buf[NAME_LEN];
    Student *s;
    id = readInt("Student ID to update: ");
    s = avlFind(root, id);
    if (!s) { printf("  Student not found.\n"); return; }
    printf("  (Press Enter to keep the current value)\n");
    printf("  Current name: %s\n", s->name);
    readLine("  New name: ", buf, sizeof buf);
    if (buf[0]) copyStr(s->name, buf, NAME_LEN);
    printf("  Current department: %s\n", s->dept);
    readLine("  New department: ", buf, DEPT_LEN);
    if (buf[0]) copyStr(s->dept, buf, DEPT_LEN);
    printf("  Current CGPA: %.2f\n", s->cgpa);
    readLine("  New CGPA: ", buf, sizeof buf);
    if (buf[0]) {
        char *end;
        double v = strtod(buf, &end);
        if (*end == '\0' && v >= 0 && v <= 10) s->cgpa = (float)v;
        else printf("  Invalid CGPA ignored.\n");
    }
    printf("  Student updated.\n");
    saveAll();
}

static void cancelReservationsOfStudent(int sid);

static void removeStudent(void)
{
    int id;
    Student *s;
    id = readInt("Student ID to remove: ");
    s = avlFind(root, id);
    if (!s) { printf("  Student not found.\n"); return; }
    if (s->borrowed > 0) {
        printf("  Cannot remove: student still holds %d book(s). Return them first.\n", s->borrowed);
        return;
    }
    cancelReservationsOfStudent(id);
    root = avlDelete(root, id);
    printf("  Student removed (their reservations were cancelled).\n");
    saveAll();
}

static void displayStudent(void)
{
    int id = readInt("Student ID: ");
    Student *s = avlFind(root, id);
    if (!s) { printf("  Student not found.\n"); return; }
    printStudentHeader();
    printStudent(s);
}

static void listStudents(int mode)   /* 1 ID, 2 name, 3 dept, 4 cgpa */
{
    int n = countStudents(root), k = 0, i;
    Student **arr;
    if (n == 0) { printf("  No students registered.\n"); return; }
    arr = (Student **)malloc(n * sizeof(Student *));
    if (!arr) { printf("Out of memory!\n"); exit(1); }
    fillStudents(root, arr, &k);            /* already sorted by ID */
    if (mode == 2) sortPtrs((void **)arr, n, cmpStuName);
    else if (mode == 3) sortPtrs((void **)arr, n, cmpStuDept);
    else if (mode == 4) sortPtrs((void **)arr, n, cmpStuCgpa);
    printStudentHeader();
    for (i = 0; i < n; i++) printStudent(arr[i]);
    printf("Total: %d student(s)\n", n);
    free(arr);
}

/* ============================ LIBRARY MODULE ============================= */
static Borrow *findBorrow(int sid, int bid)
{
    Borrow *b;
    for (b = borrows; b; b = b->next)
        if (b->studentId == sid && b->bookId == bid) return b;
    return NULL;
}

static void addBook(void)
{
    int id, total;
    char title[TITLE_LEN], author[AUTHOR_LEN];
    id = readInt("Book ID (positive number): ");
    if (id <= 0) { printf("  ID must be positive.\n"); return; }
    if (findBook(id)) { printf("  A book with ID %d already exists.\n", id); return; }
    readNonEmpty("Title: ", title, sizeof title);
    readNonEmpty("Author: ", author, sizeof author);
    total = readIntRange("Number of copies (1-1000): ", 1, 1000);
    hashInsert(table, HASH_SIZE, newBook(id, title, author, total, total));
    printf("  Book added.\n");
    saveAll();
}

static void updateBook(void)
{
    int id, nt, issued;
    char buf[TITLE_LEN];
    Book *b;
    id = readInt("Book ID to update: ");
    b = findBook(id);
    if (!b) { printf("  Book not found.\n"); return; }
    printf("  (Press Enter to keep the current value)\n");
    printf("  Current title: %s\n", b->title);
    readLine("  New title: ", buf, sizeof buf);
    if (buf[0]) copyStr(b->title, buf, TITLE_LEN);
    printf("  Current author: %s\n", b->author);
    readLine("  New author: ", buf, AUTHOR_LEN);
    if (buf[0]) copyStr(b->author, buf, AUTHOR_LEN);
    issued = b->total - b->avail;
    printf("  Current total copies: %d (issued: %d)\n", b->total, issued);
    readLine("  New total copies: ", buf, 20);
    if (buf[0]) {
        char *end;
        long v = strtol(buf, &end, 10);
        if (*end == '\0' && v >= issued && v <= 1000 && v >= 1) {
            nt = (int)v;
            b->avail += nt - b->total;
            b->total = nt;
        } else printf("  Invalid count ignored (must be >= issued copies).\n");
    }
    printf("  Book updated.\n");
    saveAll();
}

static void removeBook(void)
{
    int id;
    Book *b;
    Resv *r, *nx;
    id = readInt("Book ID to remove: ");
    b = findBook(id);
    if (!b) { printf("  Book not found.\n"); return; }
    if (b->avail != b->total) {
        printf("  Cannot remove: %d copy/copies are still issued.\n", b->total - b->avail);
        return;
    }
    for (r = b->front; r; r = nx) { nx = r->next; free(r); }
    hashRemove(table, HASH_SIZE, id);
    free(b);
    printf("  Book removed.\n");
    saveAll();
}

static void displayCatalog(void)
{
    int n = countBooks(), i;
    Book **arr;
    if (n == 0) { printf("  Catalog is empty.\n"); return; }
    arr = (Book **)malloc(n * sizeof(Book *));
    if (!arr) { printf("Out of memory!\n"); exit(1); }
    collectBooks(arr);
    sortPtrs((void **)arr, n, cmpBookTitle);
    printBookHeader();
    for (i = 0; i < n; i++) printBook(arr[i]);
    printf("Total titles: %d\n", n);
    free(arr);
}

static void searchBook(void)
{
    int ch = readIntRange("Search by: 1) Book ID  2) Title : ", 1, 2);
    if (ch == 1) {
        Book *b = findBook(readInt("Book ID: "));
        if (!b) { printf("  Book not found.\n"); return; }
        printBookHeader();
        printBook(b);
    } else {
        char key[TITLE_LEN];
        int n = countBooks(), i, found = 0;
        Book **arr;
        readNonEmpty("Title (or part of it): ", key, sizeof key);
        arr = (Book **)malloc((n ? n : 1) * sizeof(Book *));
        if (!arr) { printf("Out of memory!\n"); exit(1); }
        collectBooks(arr);
        sortPtrs((void **)arr, n, cmpBookTitle);
        for (i = 0; i < n; i++) {
            if (ciContains(arr[i]->title, key)) {
                if (!found) printBookHeader();
                printBook(arr[i]);
                found++;
            }
        }
        if (!found) printf("  No book matches \"%s\".\n", key);
        free(arr);
    }
}

/* returns 0 if the student may borrow the book, otherwise an error code */
static int checkIssue(Student *s, Book *b)
{
    if (!s) return 1;
    if (!b) return 2;
    if (findBorrow(s->id, b->id)) return 5;
    if (s->borrowed >= MAX_BORROW) return 4;
    if (b->avail <= 0) return 3;
    return 0;
}

static void doIssue(Student *s, Book *b)
{
    Borrow *r = (Borrow *)malloc(sizeof(Borrow));
    if (!r) { printf("Out of memory!\n"); exit(1); }
    r->studentId = s->id;
    r->bookId = b->id;
    r->issued = (long)time(NULL);
    r->next = borrows;
    borrows = r;
    b->avail--;
    s->borrowed++;
}

static void issueBookMenu(int sid)   /* sid = 0 -> admin asks for the student ID */
{
    int bid, code;
    Student *s;
    Book *b;
    if (sid == 0) sid = readInt("Student ID: ");
    s = avlFind(root, sid);
    if (!s) { printf("  Student %d is not registered.\n", sid); return; }
    bid = readInt("Book ID: ");
    b = findBook(bid);
    code = checkIssue(s, b);
    switch (code) {
    case 0:
        doIssue(s, b);
        printf("  Book '%s' issued to %s. Copies left: %d\n", b->title, s->name, b->avail);
        saveAll();
        break;
    case 2: printf("  Book not found.\n"); break;
    case 3:
        printf("  No copy of '%s' is available.\n", b->title);
        {
            char a[10];
            readLine("  Join the waiting list? (y/n): ", a, sizeof a);
            if (a[0] == 'y' || a[0] == 'Y') {
                Resv *r;
                for (r = b->front; r; r = r->next)
                    if (r->studentId == sid) { printf("  Already on the waiting list.\n"); return; }
                r = (Resv *)malloc(sizeof(Resv));
                if (!r) { printf("Out of memory!\n"); exit(1); }
                r->studentId = sid; r->when = (long)time(NULL); r->next = NULL;
                if (b->rear) b->rear->next = r; else b->front = r;
                b->rear = r;
                printf("  Reservation placed. Position in queue: %d\n", queueLen(b));
                saveAll();
            }
        }
        break;
    case 4: printf("  Borrow limit (%d books) reached.\n", MAX_BORROW); break;
    case 5: printf("  Student already holds a copy of this book.\n"); break;
    }
}

/* offer returned copies to the waiting list (FIFO), skipping invalid requests */
static void processWaitlist(Book *b)
{
    while (b->avail > 0 && b->front) {
        Resv *r = b->front;
        Student *s = avlFind(root, r->studentId);
        b->front = r->next;
        if (!b->front) b->rear = NULL;
        if (!s)
            printf("  Waiting-list entry of student %d skipped (not registered).\n", r->studentId);
        else if (findBorrow(s->id, b->id))
            printf("  %s already holds this book; reservation dropped.\n", s->name);
        else if (s->borrowed >= MAX_BORROW)
            printf("  %s reached the borrow limit; reservation dropped.\n", s->name);
        else {
            doIssue(s, b);
            printf("  >> Copy offered and issued to next in waiting list: %s (ID %d)\n", s->name, s->id);
        }
        free(r);
    }
}

static void returnBookMenu(void)
{
    int sid = readInt("Student ID: "), bid = readInt("Book ID: ");
    Student *s = avlFind(root, sid);
    Book *b = findBook(bid);
    Borrow *cur, *prev = NULL;
    if (!s) { printf("  Student not found.\n"); return; }
    if (!b) { printf("  Book not found.\n"); return; }
    for (cur = borrows; cur; prev = cur, cur = cur->next)
        if (cur->studentId == sid && cur->bookId == bid) break;
    if (!cur) { printf("  No such borrowing record.\n"); return; }
    if (prev) prev->next = cur->next; else borrows = cur->next;
    free(cur);
    if (b->avail < b->total) b->avail++;
    if (s->borrowed > 0) s->borrowed--;
    printf("  Book '%s' returned by %s.\n", b->title, s->name);
    processWaitlist(b);
    saveAll();
}

static void viewMyBooks(int sid)
{
    Borrow *r;
    int n = 0;
    char d[20];
    for (r = borrows; r; r = r->next) {
        if (r->studentId == sid) {
            Book *b = findBook(r->bookId);
            if (!n) printf("\n%-6s %-35s %-12s\n", "BookID", "Title", "Issued on");
            fmtDate(r->issued, d);
            printf("%-6d %-35.35s %-12s\n", r->bookId, b ? b->title : "(removed)", d);
            n++;
        }
    }
    if (!n) printf("  No books currently borrowed.\n");
}

static void showWaitingList(void)
{
    int bid = readInt("Book ID: ");
    Book *b = findBook(bid);
    Resv *r;
    int pos = 1;
    char d[20];
    if (!b) { printf("  Book not found.\n"); return; }
    printf("\nWaiting list for '%s' (available copies: %d)\n", b->title, b->avail);
    if (!b->front) { printf("  (empty)\n"); return; }
    printf("%-4s %-8s %-25s %-12s %s\n", "Pos", "StudentID", "Name", "Requested", "Status");
    for (r = b->front; r; r = r->next, pos++) {
        Student *s = avlFind(root, r->studentId);
        fmtDate(r->when, d);
        printf("%-4d %-8d %-25.25s %-12s %s\n", pos, r->studentId,
               s ? s->name : "-", d, s ? "valid" : "INVALID (not registered)");
    }
}

static void cancelReservation(void)
{
    int bid = readInt("Book ID: "), sid = readInt("Student ID whose reservation to cancel: ");
    Book *b = findBook(bid);
    Resv *cur, *prev = NULL;
    if (!b) { printf("  Book not found.\n"); return; }
    for (cur = b->front; cur; prev = cur, cur = cur->next)
        if (cur->studentId == sid) break;
    if (!cur) { printf("  Reservation not found.\n"); return; }
    if (prev) prev->next = cur->next; else b->front = cur->next;
    if (b->rear == cur) b->rear = prev;
    free(cur);
    printf("  Reservation cancelled.\n");
    saveAll();
}

static void cancelReservationsOfStudent(int sid)
{
    int i;
    Book *b;
    for (i = 0; i < HASH_SIZE; i++) {
        for (b = table[i]; b; b = b->next) {
            Resv *cur = b->front, *prev = NULL, *nx;
            while (cur) {
                nx = cur->next;
                if (cur->studentId == sid) {
                    if (prev) prev->next = nx; else b->front = nx;
                    if (b->rear == cur) b->rear = prev;
                    free(cur);
                } else prev = cur;
                cur = nx;
            }
        }
    }
}

static void purgeInvalidReservations(void)
{
    int i, removed = 0;
    Book *b;
    for (i = 0; i < HASH_SIZE; i++) {
        for (b = table[i]; b; b = b->next) {
            Resv *cur = b->front, *prev = NULL, *nx;
            while (cur) {
                nx = cur->next;
                if (!avlFind(root, cur->studentId)) {
                    if (prev) prev->next = nx; else b->front = nx;
                    if (b->rear == cur) b->rear = prev;
                    free(cur);
                    removed++;
                } else prev = cur;
                cur = nx;
            }
        }
    }
    printf("  %d invalid reservation(s) removed.\n", removed);
    saveAll();
}

/* ========================= COMPLAINT MODULE (heap) ======================= */
static int cless(int a, int b)
{
    if (comps[a].priority != comps[b].priority) return comps[a].priority < comps[b].priority;
    return a < b;      /* equal priority -> earlier submission first (FIFO) */
}

static void heapPush(int idx)
{
    int i, p, t;
    if (hsize == hcap) {
        hcap = hcap ? hcap * 2 : 16;
        heap = (int *)realloc(heap, hcap * sizeof(int));
        if (!heap) { printf("Out of memory!\n"); exit(1); }
    }
    heap[hsize] = idx;
    i = hsize++;
    while (i > 0) {
        p = (i - 1) / 2;
        if (cless(heap[i], heap[p])) { t = heap[i]; heap[i] = heap[p]; heap[p] = t; i = p; }
        else break;
    }
    comps[idx].inHeap = 1;
}

static int heapPop(void)
{
    int top = heap[0], i = 0, l, r, m, t;
    heap[0] = heap[--hsize];
    for (;;) {
        l = 2 * i + 1; r = l + 1; m = i;
        if (l < hsize && cless(heap[l], heap[m])) m = l;
        if (r < hsize && cless(heap[r], heap[m])) m = r;
        if (m == i) break;
        t = heap[i]; heap[i] = heap[m]; heap[m] = t;
        i = m;
    }
    comps[top].inHeap = 0;
    return top;
}

static void rebuildHeap(void)
{
    int i;
    hsize = 0;
    for (i = 0; i < ncomps; i++) comps[i].inHeap = 0;
    for (i = 0; i < ncomps; i++)
        if (comps[i].status == S_PENDING) heapPush(i);
}

static int addComplaintRecord(int sid, int cat, int prio, const char *desc)
{
    Complaint *c;
    if (ncomps == capcomps) {
        capcomps = capcomps ? capcomps * 2 : 16;
        comps = (Complaint *)realloc(comps, capcomps * sizeof(Complaint));
        if (!comps) { printf("Out of memory!\n"); exit(1); }
    }
    c = &comps[ncomps];
    memset(c, 0, sizeof *c);
    c->id = ncomps + 1;
    c->studentId = sid;
    c->category = cat;
    c->priority = prio;
    c->status = S_PENDING;
    c->created = (long)time(NULL);
    copyStr(c->desc, desc, DESC_LEN);
    ncomps++;
    heapPush(ncomps - 1);
    return c->id;
}

static void submitComplaint(int sid)
{
    int cat, prio, i, id;
    char desc[DESC_LEN];
    printf("Category:\n");
    for (i = 1; i <= 6; i++) printf("  %d) %s\n", i, CATEGORY[i]);
    cat = readIntRange("Choose (1-6): ", 1, 6);
    printf("Priority: 1) Critical  2) High  3) Medium  4) Low\n");
    prio = readIntRange("Choose (1-4): ", 1, 4);
    readNonEmpty("Describe the problem: ", desc, sizeof desc);
    id = addComplaintRecord(sid, cat, prio, desc);
    printf("  Complaint registered. Your complaint number is #%d\n", id);
    saveAll();
}

static void myComplaints(int sid)
{
    int i, n = 0;
    for (i = 0; i < ncomps; i++) {
        if (comps[i].studentId == sid) { printComplaint(&comps[i]); n++; }
    }
    if (!n) printf("  You have not submitted any complaints.\n");
}

static void mergeSortInt(int *a, int *tmp, int lo, int hi, int mode)
{
    int mid, i, j, k, c;
    if (hi <= lo) return;
    mid = (lo + hi) / 2;
    mergeSortInt(a, tmp, lo, mid, mode);
    mergeSortInt(a, tmp, mid + 1, hi, mode);
    i = lo; j = mid + 1; k = lo;
    while (i <= mid && j <= hi) {
        c = (mode == 1) ? cmpCompPrio(&a[i], &a[j]) : cmpCompStatus(&a[i], &a[j]);
        if (c <= 0) tmp[k++] = a[i++]; else tmp[k++] = a[j++];
    }
    while (i <= mid) tmp[k++] = a[i++];
    while (j <= hi) tmp[k++] = a[j++];
    for (k = lo; k <= hi; k++) a[k] = tmp[k];
}

static void showComplaintsSorted(int mode, int onlyPending)   /* mode 1 priority, 2 status */
{
    int *idx, *tmp, n = 0, i;
    if (ncomps == 0) { printf("  No complaints.\n"); return; }
    idx = (int *)malloc(ncomps * sizeof(int));
    tmp = (int *)malloc(ncomps * sizeof(int));
    if (!idx || !tmp) { printf("Out of memory!\n"); exit(1); }
    for (i = 0; i < ncomps; i++)
        if (!onlyPending || comps[i].status == S_PENDING) idx[n++] = i;
    if (n == 0) { printf("  No matching complaints.\n"); free(idx); free(tmp); return; }
    mergeSortInt(idx, tmp, 0, n - 1, mode);
    printf("\n");
    for (i = 0; i < n; i++) printComplaint(&comps[idx[i]]);
    printf("Total: %d complaint(s)\n", n);
    free(idx);
    free(tmp);
}

static void nextComplaint(void)
{
    while (hsize > 0) {
        int idx = heapPop();
        if (comps[idx].status == S_PENDING) {
            comps[idx].status = S_INPROGRESS;
            printf("\n  Next complaint selected for action (now In Progress):\n");
            printComplaint(&comps[idx]);
            saveAll();
            return;
        }
    }
    printf("  No pending complaints.\n");
}

static void updateComplaintStatus(void)
{
    int id = readInt("Complaint number: "), st;
    Complaint *c;
    if (id < 1 || id > ncomps) { printf("  Complaint not found.\n"); return; }
    c = &comps[id - 1];
    printComplaint(c);
    printf("New status: 1) Pending  2) In Progress  3) Resolved\n");
    st = readIntRange("Choose (1-3): ", 1, 3);
    c->status = st;
    if (st == S_PENDING && !c->inHeap) heapPush(id - 1);
    printf("  Status updated to %s.\n", STATUS_NAME[st]);
    saveAll();
}

static void changeComplaintPriority(void)
{
    int id = readInt("Complaint number: ");
    if (id < 1 || id > ncomps) { printf("  Complaint not found.\n"); return; }
    printf("Priority: 1) Critical  2) High  3) Medium  4) Low\n");
    comps[id - 1].priority = readIntRange("Choose (1-4): ", 1, 4);
    rebuildHeap();
    printf("  Priority changed.\n");
    saveAll();
}

/* ============================ REPORTS ==================================== */
static void summaryReport(void)
{
    int ns = countStudents(root), nb = countBooks(), i;
    int totalCopies = 0, availCopies = 0, issued = 0, waiting = 0;
    int pend = 0, prog = 0, res = 0;
    Book *b;
    Borrow *r;
    for (i = 0; i < HASH_SIZE; i++)
        for (b = table[i]; b; b = b->next) {
            totalCopies += b->total;
            availCopies += b->avail;
            waiting += queueLen(b);
        }
    for (r = borrows; r; r = r->next) issued++;
    for (i = 0; i < ncomps; i++) {
        if (comps[i].status == S_PENDING) pend++;
        else if (comps[i].status == S_INPROGRESS) prog++;
        else res++;
    }
    printf("\n========== SUMMARY REPORT ==========\n");
    printf("Registered students   : %d\n", ns);
    printf("Book titles           : %d\n", nb);
    printf("Total copies          : %d\n", totalCopies);
    printf("Available copies      : %d\n", availCopies);
    printf("Issued copies         : %d\n", issued);
    printf("Reservations waiting  : %d\n", waiting);
    printf("Complaints  pending   : %d\n", pend);
    printf("            in progress: %d\n", prog);
    printf("            resolved  : %d\n", res);
}

static void issuedBooksReport(void)
{
    Borrow *r;
    int n = 0;
    char d[20];
    for (r = borrows; r; r = r->next) {
        Student *s = avlFind(root, r->studentId);
        Book *b = findBook(r->bookId);
        if (!n) printf("\n%-8s %-22s %-6s %-30s %-12s\n", "Student", "Name", "BookID", "Title", "Issued on");
        fmtDate(r->issued, d);
        printf("%-8d %-22.22s %-6d %-30.30s %-12s\n", r->studentId, s ? s->name : "?",
               r->bookId, b ? b->title : "?", d);
        n++;
    }
    if (!n) printf("  No books are currently issued.\n");
}

static void availableBooksReport(void)
{
    int n = countBooks(), i, found = 0;
    Book **arr;
    if (!n) { printf("  Catalog is empty.\n"); return; }
    arr = (Book **)malloc(n * sizeof(Book *));
    if (!arr) { printf("Out of memory!\n"); exit(1); }
    collectBooks(arr);
    sortPtrs((void **)arr, n, cmpBookTitle);
    for (i = 0; i < n; i++)
        if (arr[i]->avail > 0) {
            if (!found) printBookHeader();
            printBook(arr[i]);
            found++;
        }
    if (!found) printf("  No book copies are available right now.\n");
    free(arr);
}

static void allReservationsReport(void)
{
    int n = countBooks(), i, any = 0;
    Book **arr;
    if (!n) { printf("  Catalog is empty.\n"); return; }
    arr = (Book **)malloc(n * sizeof(Book *));
    if (!arr) { printf("Out of memory!\n"); exit(1); }
    collectBooks(arr);
    sortPtrs((void **)arr, n, cmpBookTitle);
    for (i = 0; i < n; i++) {
        if (arr[i]->front) {
            Resv *r;
            int pos = 1;
            any = 1;
            printf("\n'%s' (ID %d):\n", arr[i]->title, arr[i]->id);
            for (r = arr[i]->front; r; r = r->next, pos++) {
                Student *s = avlFind(root, r->studentId);
                printf("   %d. Student %d (%s)\n", pos, r->studentId, s ? s->name : "invalid");
            }
        }
    }
    if (!any) printf("  No reservations.\n");
    free(arr);
}

/* ============================ PERSISTENCE ================================ */
static void saveStudentsRec(Student *r, FILE *f)
{
    if (!r) return;
    saveStudentsRec(r->left, f);
    fprintf(f, "%d|%s|%s|%.2f\n", r->id, r->name, r->dept, r->cgpa);
    saveStudentsRec(r->right, f);
}

static void saveAll(void)
{
    FILE *f;
    int i;
    Book *b;
    Borrow *r;
    Resv *q;

    f = fopen(F_STUDENTS, "w");
    if (f) { saveStudentsRec(root, f); fclose(f); }

    f = fopen(F_BOOKS, "w");
    if (f) {
        for (i = 0; i < HASH_SIZE; i++)
            for (b = table[i]; b; b = b->next)
                fprintf(f, "%d|%s|%s|%d|%d\n", b->id, b->title, b->author, b->total, b->avail);
        fclose(f);
    }
    f = fopen(F_BORROWS, "w");
    if (f) {
        for (r = borrows; r; r = r->next)
            fprintf(f, "%d|%d|%ld\n", r->studentId, r->bookId, r->issued);
        fclose(f);
    }
    f = fopen(F_RESERVE, "w");
    if (f) {
        for (i = 0; i < HASH_SIZE; i++)
            for (b = table[i]; b; b = b->next)
                for (q = b->front; q; q = q->next)       /* queue order preserved */
                    fprintf(f, "%d|%d|%ld\n", b->id, q->studentId, q->when);
        fclose(f);
    }
    f = fopen(F_COMPLAINTS, "w");
    if (f) {
        for (i = 0; i < ncomps; i++)
            fprintf(f, "%d|%d|%d|%d|%d|%ld|%s\n", comps[i].id, comps[i].studentId,
                    comps[i].category, comps[i].priority, comps[i].status,
                    comps[i].created, comps[i].desc);
        fclose(f);
    }
}

/* split a line on '|' keeping empty fields; returns number of fields */
static int splitFields(char *line, char *fields[], int maxf)
{
    int n = 0;
    char *p = line;
    fields[n++] = p;
    while (*p && n < maxf) {
        if (*p == '|') { *p = '\0'; fields[n++] = p + 1; }
        p++;
    }
    return n;
}

static void stripNL(char *s)
{
    int l = (int)strlen(s);
    while (l > 0 && (s[l - 1] == '\n' || s[l - 1] == '\r')) s[--l] = '\0';
}

static void loadAll(void)
{
    FILE *f;
    char line[512], *fl[8];
    int n;
    Borrow *r;

    f = fopen(F_STUDENTS, "r");
    if (f) {
        while (fgets(line, sizeof line, f)) {
            stripNL(line);
            n = splitFields(line, fl, 8);
            if (n >= 4 && atoi(fl[0]) > 0 && !avlFind(root, atoi(fl[0])))
                root = avlInsert(root, newStudent(atoi(fl[0]), fl[1], fl[2], (float)atof(fl[3])));
        }
        fclose(f);
    }
    f = fopen(F_BOOKS, "r");
    if (f) {
        while (fgets(line, sizeof line, f)) {
            stripNL(line);
            n = splitFields(line, fl, 8);
            if (n >= 5 && atoi(fl[0]) > 0 && !findBook(atoi(fl[0])))
                hashInsert(table, HASH_SIZE,
                           newBook(atoi(fl[0]), fl[1], fl[2], atoi(fl[3]), atoi(fl[4])));
        }
        fclose(f);
    }
    f = fopen(F_BORROWS, "r");
    if (f) {
        Borrow *tail = NULL;
        while (fgets(line, sizeof line, f)) {
            Student *s;
            stripNL(line);
            n = splitFields(line, fl, 8);
            if (n < 3) continue;
            s = avlFind(root, atoi(fl[0]));
            if (!s || !findBook(atoi(fl[1]))) continue;
            r = (Borrow *)malloc(sizeof(Borrow));
            if (!r) exit(1);
            r->studentId = atoi(fl[0]);
            r->bookId = atoi(fl[1]);
            r->issued = atol(fl[2]);
            r->next = NULL;
            if (tail) tail->next = r; else borrows = r;
            tail = r;
            s->borrowed++;
        }
        fclose(f);
    }
    f = fopen(F_RESERVE, "r");
    if (f) {
        while (fgets(line, sizeof line, f)) {
            Book *b;
            Resv *q;
            stripNL(line);
            n = splitFields(line, fl, 8);
            if (n < 3) continue;
            b = findBook(atoi(fl[0]));
            if (!b) continue;
            q = (Resv *)malloc(sizeof(Resv));
            if (!q) exit(1);
            q->studentId = atoi(fl[1]);
            q->when = atol(fl[2]);
            q->next = NULL;
            if (b->rear) b->rear->next = q; else b->front = q;
            b->rear = q;
        }
        fclose(f);
    }
    f = fopen(F_COMPLAINTS, "r");
    if (f) {
        while (fgets(line, sizeof line, f)) {
            Complaint *c;
            int cat, pr, st;
            stripNL(line);
            n = splitFields(line, fl, 7);
            if (n < 7) continue;
            cat = atoi(fl[2]); pr = atoi(fl[3]); st = atoi(fl[4]);
            if (cat < 1 || cat > 6 || pr < 1 || pr > 4 || st < 1 || st > 3) continue;
            addComplaintRecord(atoi(fl[1]), cat, pr, fl[6]);
            c = &comps[ncomps - 1];
            c->status = st;
            c->created = atol(fl[5]);
        }
        fclose(f);
        rebuildHeap();   /* only pending complaints stay in the heap */
    }
}

static void loadSampleData(void)
{
    int i;
    struct { int id; const char *n, *d; float g; } st[] = {
        {101, "Aarav Sharma", "CSE", 8.9f}, {102, "Diya Patel", "ECE", 9.2f},
        {103, "Rohan Mehta", "CSE", 7.5f},  {104, "Sneha Reddy", "MECH", 8.1f},
        {105, "Kabir Singh", "ECE", 6.8f}
    };
    struct { int id; const char *t, *a; int c; } bk[] = {
        {1, "Data Structures in C", "Reema Thareja", 2},
        {2, "The C Programming Language", "Kernighan & Ritchie", 1},
        {3, "Introduction to Algorithms", "Cormen", 1},
        {4, "Digital Electronics", "Morris Mano", 3},
        {5, "Operating System Concepts", "Silberschatz", 2}
    };
    for (i = 0; i < 5; i++)
        if (!avlFind(root, st[i].id))
            root = avlInsert(root, newStudent(st[i].id, st[i].n, st[i].d, st[i].g));
    for (i = 0; i < 5; i++)
        if (!findBook(bk[i].id))
            hashInsert(table, HASH_SIZE, newBook(bk[i].id, bk[i].t, bk[i].a, bk[i].c, bk[i].c));
    addComplaintRecord(101, 3, P_HIGH, "No water supply in hostel block B");
    addComplaintRecord(102, 2, P_CRITICAL, "Sparking switchboard in Lab 3");
    addComplaintRecord(103, 1, P_LOW, "Projector in room 204 is blurry");
    addComplaintRecord(104, 5, P_MEDIUM, "Library AC not working");
    printf("  Sample data loaded (5 students, 5 books, 4 complaints).\n");
    saveAll();
}

/* ============================ BENCHMARK ================================== */
static double ms(clock_t a, clock_t b) { return 1000.0 * (double)(b - a) / CLOCKS_PER_SEC; }

static void benchmark(void)
{
    int sizes[4] = { 1000, 5000, 10000, 20000 };
    int s, i, j, n, q = 20000, found;
    printf("\n=========== PERFORMANCE STUDY (times in ms) ===========\n");
    printf("%-7s | %-24s | %-24s | %-24s\n", "n", "Student lookup x20000", "Book search x20000", "Sort by name");
    printf("%-7s | %-11s %-12s | %-11s %-12s | %-11s %-12s\n", "", "AVL", "Linear", "Hash", "Linear",
           "MergeSort", "InsertSort");
    printf("--------------------------------------------------------------------------------------\n");
    for (s = 0; s < 4; s++) {
        Student *broot = NULL, **arr;
        Book **btab, **barr;
        int *perm;
        clock_t t0;
        double tAvl, tLinS, tHash, tLinB, tMerge, tIns;
        n = sizes[s];
        srand(12345 + s);

        perm = (int *)malloc(n * sizeof(int));
        arr = (Student **)malloc(n * sizeof(Student *));
        barr = (Book **)malloc(n * sizeof(Book *));
        btab = (Book **)calloc(HASH_SIZE, sizeof(Book *));
        if (!perm || !arr || !barr || !btab) { printf("Out of memory\n"); return; }
        for (i = 0; i < n; i++) perm[i] = i + 1;
        for (i = n - 1; i > 0; i--) { j = rand() % (i + 1); found = perm[i]; perm[i] = perm[j]; perm[j] = found; }

        for (i = 0; i < n; i++) {
            char nm[NAME_LEN];
            sprintf(nm, "S%05d%05d", rand(), rand());
            arr[i] = newStudent(perm[i], nm, "CSE", 5.0f);
            barr[i] = newBook(perm[i], nm, "A", 1, 1);
            hashInsert(btab, HASH_SIZE, barr[i]);
        }
        /* arr/barr are in random ID order = unsorted storage; build tree from copies */
        for (i = 0; i < n; i++)
            broot = avlInsert(broot, newStudent(arr[i]->id, arr[i]->name, arr[i]->dept, arr[i]->cgpa));

        /* AVL lookup */
        srand(777);
        found = 0;
        t0 = clock();
        for (i = 0; i < q; i++) if (avlFind(broot, rand() % n + 1)) found++;
        tAvl = ms(t0, clock());
        /* linear lookup */
        srand(777);
        t0 = clock();
        for (i = 0; i < q; i++) {
            int key = rand() % n + 1;
            for (j = 0; j < n; j++) if (arr[j]->id == key) { found++; break; }
        }
        tLinS = ms(t0, clock());
        /* hash search */
        srand(888);
        t0 = clock();
        for (i = 0; i < q; i++) if (hashFind(btab, HASH_SIZE, rand() % n + 1)) found++;
        tHash = ms(t0, clock());
        /* linear book search */
        srand(888);
        t0 = clock();
        for (i = 0; i < q; i++) {
            int key = rand() % n + 1;
            for (j = 0; j < n; j++) if (barr[j]->id == key) { found++; break; }
        }
        tLinB = ms(t0, clock());
        /* sorting */
        {
            void **c1 = (void **)malloc(n * sizeof(void *)), **c2 = (void **)malloc(n * sizeof(void *));
            for (i = 0; i < n; i++) { c1[i] = arr[i]; c2[i] = arr[i]; }
            t0 = clock(); sortPtrs(c1, n, cmpStuName); tMerge = ms(t0, clock());
            t0 = clock(); insertionSort(c2, n, cmpStuName); tIns = ms(t0, clock());
            free(c1); free(c2);
        }
        printf("%-7d | %-11.2f %-12.2f | %-11.2f %-12.2f | %-11.2f %-12.2f\n",
               n, tAvl, tLinS, tHash, tLinB, tMerge, tIns);

        for (i = 0; i < n; i++) { free(arr[i]); free(barr[i]); }
        freeTree(broot);
        free(arr); free(barr); free(btab); free(perm);
    }
    printf("\nObservation: AVL lookup / hash search stay almost flat as n grows (O(log n) / O(1)),\n");
    printf("while linear search grows proportionally to n. Merge sort (O(n log n)) scales far\n");
    printf("better than insertion sort (O(n^2)).\n");
}

/* ============================== MENUS ==================================== */
static void studentMenu(void)
{
    int sid = readInt("Enter your Student ID: "), ch;
    Student *s = avlFind(root, sid);
    if (!s) { printf("  Student ID %d is not registered.\n", sid); return; }
    printf("\nWelcome, %s!\n", s->name);
    do {
        printf("\n---- STUDENT MENU ----\n"
               "1. View my details\n2. Search a book\n3. View catalog\n"
               "4. Request a book (issue / reserve)\n5. My borrowed books\n"
               "6. Submit a complaint\n7. Check my complaint status\n0. Back\n");
        ch = readIntRange("Choice: ", 0, 7);
        s = avlFind(root, sid);
        if (!s) { printf("  Your record no longer exists.\n"); return; }
        switch (ch) {
        case 1: printStudentHeader(); printStudent(s); break;
        case 2: searchBook(); break;
        case 3: displayCatalog(); break;
        case 4: issueBookMenu(sid); break;
        case 5: viewMyBooks(sid); break;
        case 6: submitComplaint(sid); break;
        case 7: myComplaints(sid); break;
        }
        if (ch != 0) pause_();
    } while (ch != 0);
}

static void adminStudents(void)
{
    int ch;
    do {
        printf("\n-- Student Management --\n1. Register student\n2. Update student\n3. Remove student\n"
               "4. Find student by ID\n5. List by ID\n6. List by name\n7. List by department\n"
               "8. List by CGPA (high to low)\n0. Back\n");
        ch = readIntRange("Choice: ", 0, 8);
        switch (ch) {
        case 1: addStudent(); break;
        case 2: updateStudent(); break;
        case 3: removeStudent(); break;
        case 4: displayStudent(); break;
        case 5: listStudents(1); break;
        case 6: listStudents(2); break;
        case 7: listStudents(3); break;
        case 8: listStudents(4); break;
        }
        if (ch != 0) pause_();
    } while (ch != 0);
}

static void adminLibrary(void)
{
    int ch;
    do {
        printf("\n-- Library Management --\n1. Add book\n2. Update book\n3. Remove book\n"
               "4. Display catalog (by title)\n5. Search book\n6. Issue book to student\n"
               "7. Return book\n8. View waiting list of a book\n9. Cancel a reservation\n"
               "10. Remove invalid reservations\n0. Back\n");
        ch = readIntRange("Choice: ", 0, 10);
        switch (ch) {
        case 1: addBook(); break;
        case 2: updateBook(); break;
        case 3: removeBook(); break;
        case 4: displayCatalog(); break;
        case 5: searchBook(); break;
        case 6: issueBookMenu(0); break;
        case 7: returnBookMenu(); break;
        case 8: showWaitingList(); break;
        case 9: cancelReservation(); break;
        case 10: purgeInvalidReservations(); break;
        }
        if (ch != 0) pause_();
    } while (ch != 0);
}

static void adminComplaints(void)
{
    int ch;
    do {
        printf("\n-- Complaint Management --\n1. Show pending complaints (by priority)\n"
               "2. Select NEXT complaint for action\n3. Update complaint status\n"
               "4. Change complaint priority\n5. All complaints by priority\n"
               "6. All complaints by status\n0. Back\n");
        ch = readIntRange("Choice: ", 0, 6);
        switch (ch) {
        case 1: showComplaintsSorted(1, 1); break;
        case 2: nextComplaint(); break;
        case 3: updateComplaintStatus(); break;
        case 4: changeComplaintPriority(); break;
        case 5: showComplaintsSorted(1, 0); break;
        case 6: showComplaintsSorted(2, 0); break;
        }
        if (ch != 0) pause_();
    } while (ch != 0);
}

static void adminReports(void)
{
    int ch;
    do {
        printf("\n-- Reports --\n1. Summary\n2. Issued books\n3. Available books (by title)\n"
               "4. All reservation lists\n5. Students by name\n6. Students by CGPA\n"
               "7. Books by title\n0. Back\n");
        ch = readIntRange("Choice: ", 0, 7);
        switch (ch) {
        case 1: summaryReport(); break;
        case 2: issuedBooksReport(); break;
        case 3: availableBooksReport(); break;
        case 4: allReservationsReport(); break;
        case 5: listStudents(2); break;
        case 6: listStudents(4); break;
        case 7: displayCatalog(); break;
        }
        if (ch != 0) pause_();
    } while (ch != 0);
}

static void adminMenu(void)
{
    char pw[40];
    int tries, ch;
    for (tries = 0; tries < 3; tries++) {
        readLine("Admin password: ", pw, sizeof pw);
        if (strcmp(pw, ADMIN_PASS) == 0) break;
        printf("  Wrong password.\n");
    }
    if (tries == 3) return;
    do {
        printf("\n======== ADMIN MENU ========\n1. Student management\n2. Library management\n"
               "3. Complaint management\n4. Reports\n5. Load sample data\n0. Logout\n");
        ch = readIntRange("Choice: ", 0, 5);
        switch (ch) {
        case 1: adminStudents(); break;
        case 2: adminLibrary(); break;
        case 3: adminComplaints(); break;
        case 4: adminReports(); break;
        case 5: loadSampleData(); pause_(); break;
        }
    } while (ch != 0);
}

int main(void)
{
    int ch;
    loadAll();
    printf("=============================================\n");
    printf("   CampusAssist - Campus Management System\n");
    printf("=============================================\n");
    do {
        printf("\n---- MAIN MENU ----\n1. Student login\n2. Administrator login\n"
               "3. Performance study\n0. Save & Exit\n");
        ch = readIntRange("Choice: ", 0, 3);
        switch (ch) {
        case 1: studentMenu(); break;
        case 2: adminMenu(); break;
        case 3: benchmark(); pause_(); break;
        }
    } while (ch != 0);
    saveAll();
    printf("Data saved. Goodbye!\n");
    return 0;
}
