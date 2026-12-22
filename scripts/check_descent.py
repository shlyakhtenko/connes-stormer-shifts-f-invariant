from itertools import permutations, product

def reduce_word(word):
    stack = []
    for c in word:
        if stack and stack[-1] == c.swapcase():
            stack.pop()
        else:
            stack.append(c)
    return ''.join(stack)

def signed(w, inv):
    return w.swapcase()[::-1] if inv else w

def substitute(w, images):
    return reduce_word(''.join(signed(images[c.lower()], c.isupper()) for c in w))

images = dict(x='cA', y='ab', z='BCa')
inverse = dict(a='xyz', b='ZYXy', c='xxyz')
for f,g in [(images,inverse),(inverse,images)]:
    for c,w in f.items():
        assert substitute(w,g) == c
changes = []
for x,y in permutations(images.values(),2):
    for i,j in product(range(2),repeat=2):
        w = reduce_word(signed(x,i)+signed(y,j))
        changes.append(len(w)-len(x))
print(len(changes),min(changes),reduce_word('cAab'),reduce_word('cAabBCa'))
assert min(changes) == 0
