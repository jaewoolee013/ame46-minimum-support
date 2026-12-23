import sys
from itertools import combinations_with_replacement as C
q=int(sys.argv[1]); print('\n'.join(''.join(map(str,c)) for c in C([0,2,3,4,5,6],6) if sum(c)==q))
