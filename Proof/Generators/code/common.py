"""The equalities between neighbouring blocks of the transfer problem.

Q is a 5 by 5 block and R a 4 by 4 block; there is one pair for each pentagon.
"""

IU, IV, IA, IB, IP = range(5)
JV, JB, JX, JP = range(4)


def edge_residual(Qw, Rw, Qx, Rx, letter):
    """The four equalities between a pentagon and the next one, as residuals."""
    rA, rB = (IU, IV) if letter == 'd' else (IV, IU)
    return [
        Qw[IA][IA] + Qx[rA][rA] + (Rx[JV][JV] if letter == 't' else 0) - 1,
        Qw[IB][IB] + Rw[JB][JB] + Qx[rB][rB] + (Rx[JV][JV] if letter == 'd' else 0) - 1,
        Qw[IA][IP] + Qx[rA][IP] + (Rx[JV][JP] if letter == 't' else 0) - 1,
        Qw[IB][IP] + Rw[JB][JP] + Qx[rB][IP] + (Rx[JV][JP] if letter == 'd' else 0) - 1,
    ]


def node_residual(Q, R):
    return [R[JX][JX] - 1, R[JX][JP] - 1, Q[IV][IA], Q[IU][IB], Q[IV][IB] + R[JV][JB]]
