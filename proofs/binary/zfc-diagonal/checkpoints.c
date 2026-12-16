/* Run the full binary table and compare the entire physical tape at selected
   ports. Compiled eight-cell transitions end early on each observed port. */
#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

typedef struct { int bit, dir, next; } Arm;
typedef struct { int state, head; unsigned word, steps, port; } Block;

int main(void) {
    int rows, reset, boot_last, return_last, start, count;
    if (scanf("%d%d%d%d%d%d", &rows, &reset, &boot_last, &return_last, &start, &count) != 6) return 2;
    Arm (*table)[2] = calloc(rows, sizeof(*table));
    for (int q=0; q<rows; q++) for (int b=0; b<2; b++) {
        Arm *a=&table[q][b];
        if (scanf("%d%d%d", &a->bit, &a->dir, &a->next)!=3) return 2;
    }
    enum { capacity=1<<22 };
    unsigned char *tape = calloc(capacity, 1);
    Block *memo = calloc((size_t)rows*512, sizeof(*memo));
    if (!table || !tape || !memo) return 2;
    int pos=capacity/2, off=0, q=start, lo=pos, hi=pos;
    int ninitial;
    if (scanf("%d", &ninitial)!=1 || ninitial<0 || ninitial >= capacity*4) return 2;
    for (int i=0; i<ninitial; ++i) {
        char b;
        if (scanf(" %c",&b)!=1 || (b!='0' && b!='1')) return 2;
        tape[pos+i/8] |= (b-'0') << (i%8);
    }
    hi=pos+ninitial/8;
    uint64_t moves=0;
    for (int port=0; port<count; ++port) {
        int n;
        if (scanf("%d",&n)!=1 || n<0 || n>=capacity*4) return 2;
        char *expected=calloc(n+1,1);
        for (int i=0; i<n; ++i) {
            if (scanf(" %c",expected+i)!=1 || (expected[i]!='0' && expected[i]!='1')) return 2;
        }
        for (;;) {
            if (q<0 || q>=rows || pos<1 || pos>=capacity-1 || off<0 || off>7) return 3;
            unsigned in=tape[pos];
            Block scratch={0};
            Block *m=(off==0 || off==7) ? &memo[(q*2+(off==7))*256+in] : &scratch;
            if (!m->steps) {
                m->state=q; m->head=off; m->word=in;
                do {
                    int old=m->state;
                    int bit=(m->word>>m->head)&1;
                    Arm a=table[old][bit];
                    if ((a.dir!=1 && a.dir!=-1) || a.next < -1 || a.next >= rows) return 4;
                    m->word=(m->word & ~(1u<<m->head)) | ((unsigned)a.bit<<m->head);
                    m->head+=a.dir; m->state=a.next;
                    m->port=(a.next==reset && (old==boot_last || old==return_last)) || a.next<0;
                    if (++m->steps > 5000000) return 5;
                } while (!m->port && m->head>=0 && m->head<8);
            }
            moves+=m->steps; tape[pos]=m->word; q=m->state; off=m->head;
            if (off<0) { off=7; --pos; }
            if (off>7) { off=0; ++pos; }
            if (pos<lo) lo=pos;
            if (pos>hi) hi=pos;
            if (m->port) break;
        }
        if ((q<0)!=(n==0)) return 6;
        long head=(long)pos*8+off;
        for (long i=8L*lo; i<8L*(hi+1); ++i) {
            int bit=(tape[i/8]>>(i%8))&1;
            int want=i>=head && i<head+n && expected[i-head]=='1';
            if (bit!=want) {
                fprintf(stderr,"port %d q%d move %" PRIu64 " relative %ld expected %d got %d\n",
                        port,q,moves,i-head,want,bit);
                return 7;
            }
        }
        if (head+n>8L*(hi+1)) return 8;
        free(expected);
        printf("%d %" PRIu64 " %d %ld %d\n",port,moves,q,head-capacity*4L,n);
        fflush(stdout);
    }
    return 0;
}
