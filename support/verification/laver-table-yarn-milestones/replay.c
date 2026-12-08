/* © 2026 maxilism. CC BY 4.0.
   Single-step the blank-start packed table, with no source or packing data. */
#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

enum { WIDTH = 262144, ORIGIN = WIDTH / 2, MAX_STATES = 149, MAX_COLORS = 4 };

typedef struct {
    unsigned char write;
    int direction;
    int next;
} Instruction;

static Instruction table[MAX_STATES + 1][MAX_COLORS];
static unsigned char tape[WIDTH];

static int read_table(FILE *stream, int states, int colors) {
    for (int q = 1; q <= states; ++q) {
        int label;
        if (fscanf(stream, "%d", &label) != 1 || label != q) return 0;
        for (int color = 0; color < colors; ++color) {
            int write, next;
            char move;
            if (fscanf(stream, " %1d%c%d", &write, &move, &next) != 3 ||
                write < 0 || write >= colors || next < 0 || next > states ||
                (move != 'L' && move != 'R')) return 0;
            table[q][color] = (Instruction){(unsigned char)write, move == 'L' ? -1 : 1, next};
        }
    }
    char trailing;
    return fscanf(stream, " %c", &trailing) == EOF && !ferror(stream);
}

static void print_snapshot(uint64_t steps, int q, int head) {
    printf("%" PRIu64 " %d %d", steps, q, head - ORIGIN);
    int i = 0;
    while (i < WIDTH) {
        int start = i;
        unsigned char color = tape[i++];
        while (i < WIDTH && tape[i] == color) ++i;
        if (color) printf(" %d:%d:%d", start - ORIGIN, i - 1 - ORIGIN, (int)color);
    }
    putchar('\n');
}

int main(int argc, char **argv) {
    if (argc != 4) return 2;
    int states = atoi(argv[1]), colors = atoi(argv[2]);
    if (states < 1 || states > MAX_STATES || colors < 2 || colors > MAX_COLORS) return 2;
    FILE *input = fopen(argv[3], "r");
    if (!input) return 2;
    int parsed = read_table(input, states, colors);
    fclose(input);
    if (!parsed) return 2;
    int q = 1, head = ORIGIN, rc;
    uint64_t steps = 0, target;
    while ((rc = scanf("%" SCNu64, &target)) == 1) {
        if (target <= steps) return 2;
        while (steps < target) {
            if (q == 0) {
                fputs("Unexpected halt before checkpoint\n", stderr);
                return 3;
            }
            Instruction arm = table[q][tape[head]];
            tape[head] = arm.write;
            q = arm.next;
            head += arm.direction;
            if (head < 0 || head >= WIDTH) {
                fputs("Exceeded tape window\n", stderr);
                return 4;
            }
            ++steps;
        }
        print_snapshot(steps, q, head);
    }
    return rc == EOF && !ferror(stdin) && steps != 0 ? 0 : 2;
}
