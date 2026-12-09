# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    OEIS A378258: unique integral solution, power-of-two parity and residues modulo 6

## Original statement

    Consider the system $A=B+5A^2$, $B\circ(A-A^2)=x$, $A=x+O(x^2)$ with $A,B\in\mathbb Q[[x]]$, where $(f\circ g)(x)=f(g(x))$ (the inner series $A-A^2$ has zero constant term). Then there is exactly one normalized solution $A=\sum_{n\ge1}a(n)x^n$ (and $B=A-5A^2$ is then determined), and all $a(n)$ are integers. For $n\ge1$, $a(n)$ is odd if and only if $n=2^j$ for some $j\ge0$. For every even $n\ge2$, $3\mid a(n)$, and $a(n)\equiv 3\pmod 6$ if $n$ is a power of two, while $a(n)\equiv0\pmod 6$ otherwise. Consequently $a(n)\not\equiv1,5\pmod 6$ for every $n>1$.

## Source or original work

    Mathesis: oeis-a378258-hanna-mod-six, version 2.
    Original manuscript: https://github.com/mathesis-papers/10.5281-zenodo.23965147-proof-of-the-modulo-six-and-parity-conjectures-in-oeis-a378258-comments/blob/b15173401b768063de76b41820f65d93ca625b2f/versions/v2/manuscript/note.tex
    Statement location: quote_1: bytes 1573..1646 sha256 6a65b182a86fa3a80e1ad25fe5ac687b9f10043ef345e93eff4f2a15dd8ba792; quote_2: bytes 2472..2920 sha256 9274667dd3547f78ba587a2e2fedb93976aa46599d79ecec7d227c9fd9719076
    Mathesis target: mathesis-papers/10.5281-zenodo.23965147-proof-of-the-modulo-six-and-parity-conjectures-in-oeis-a378258-comments/direct-82aca17b632afdc0ec6ced3f
    Source SHA-256: 7072d873edc9f483102142c1101da7a7dc29f9041c38521038b2df9d9a9a9751
    Target SHA-256: 873c874f8f478dcba32df9c4415f553fb869adabb4f29b435c3b709d5c87baa3
    Public package SHA-256: 3b724a4c539ee3f6e4e67b913fe01e2230c1378e525346009e40c79e1aa3cfd4

## Definitions and assumptions

    definitions: The system (system): $A=B+5A^2$, $B\circ(A-A^2)=x$, $A=x+O(x^2)$, $A,B\in\mathbb Q[[x]]$. Products and powers are ordinary products of formal power series; $(f\circ g)(x)=f(g(x))$, always with inner series of zero constant term, so $[x^n](f\circ g)=\sum_{k\le n}[x^k]f\,[x^n]g^k$. A normalized solution is a pair $(A,B)$ with $A=x+O(x^2)$ (zero constant coefficient, linear coefficient 1). $a(n)=[x^n]A$.
    
    domains: $A,B$ range over $\mathbb Q[[x]]$; $n,j$ over $\mathbb N$; integer representatives $a(n)\in\mathbb Z$.
    
    quantifiers: (i) there exist $A,B$ solving the system; (ii) for all solutions $(A,B),(A',B')$, $A=A'$; (iii) for every solution $(A,B)$ there is $a:\mathbb N\to\mathbb Z$ with $[x^n]A=a(n)$ for all $n$ such that: for all $n\ge1$, $a(n)$ odd iff $\exists j\ge0$, $n=2^j$; for all even $n\ge2$, $3\mid a(n)$ and $a(n)\bmod 6$ is $3$ if $n$ is a power of two and $0$ otherwise; for all $n>1$, $a(n)\not\equiv1,5 \pmod 6$.
    
    assumptions: Only the defining system with the normalization $A=x+O(x^2)$ over $\mathbb Q$.
    
    boundaries: $n=1$: $a(1)=1$ is odd and $1=2^0$ is a power of two; the modulo-six exclusion is only for $n>1$. $n=0$: $a(0)=0$, not covered by the parity clause ($n\ge1$). $n=2$: $a(2)=3\equiv3\pmod6$.
    
    nonvacuity: The paper constructs the solution ($A=C\circ J$, $B=S$ with $S\circ S=5x-4C$), and lists the first terms $1, 3, 22, 219, 2530, 31830, 422652, 5820099$; e.g. $a(4)=219\equiv3\pmod 6$, $a(6)=31830\equiv0\pmod6$.
    
    prerequisites: Lemma leading (c2), Lemma root (c3), the Catalan series $C=x+C^2$ and its parity criterion over $\mathbb F_2$ (Deutsch–Sagan Theorem 2.1), uniqueness of compositional inverses, and the reflection argument modulo 3.
