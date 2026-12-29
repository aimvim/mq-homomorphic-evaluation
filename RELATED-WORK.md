# Related work and the claim made here

We checked the literature on preprocessing with masked inputs, offset functions, placement of relinearization, polynomial generators, affine program analysis, catalecticants of quadratic forms and modular dimensions of orthogonal group representations. This was a focused search. We make no claim of priority.

## The closest numerical precedent

[Arslan and Sin, *Some simple modules for classical groups and p-ranks of orthogonal and Hermitian geometries*](https://arxiv.org/pdf/0908.3035), Theorems 1.1 and 1.2, give the relevant simple-module dimensions. For a form on $d$ variables, put the orthogonal representation in ambient dimension $d+2$ and take weight $h\omega_1$. In the range common to both calculations, the exceptional smaller weight is $h-2i_*$ with $p$ dividing $d+2(h-i_*)$. This matches the subtraction in Section 7.

The coincidence is concrete. The vectors $(1,y,Q(y))$ are isotropic for the form used in Section 7. The bilinear pairing of two such vectors equals $Q(y-z)$. Our proof calculates the rank directly on this affine chart by differentiating a power of a quadratic form. The numerical dimension formula itself has a clear precedent.

[Flavi, *Decompositions of powers of quadrics*](https://arxiv.org/abs/2411.03161), treats powers of quadrics over the complex numbers. The use of derivative maps to study these powers has established algebraic context. The finite-field calculation in this draft keeps track of a scalar that can vanish in positive characteristic.

## Other points of contact

| Reference | Relationship |
| --- | --- |
| [Beaver, *Efficient multiparty protocols using circuit randomization*](https://doi.org/10.1007/3-540-46766-1_34) and [Applebaum, Ishai and Kushilevitz, *How to garble arithmetic circuits*](https://eprint.iacr.org/2012/255) | Preprocessing and arithmetic encodings are established techniques. |
| [Barbosa, Catalano and Fiore, *Labeled homomorphic encryption*](https://eprint.iacr.org/2017/326) | Offline work can exploit knowledge of the functions the evaluator will compute. |
| [Boyle et al., *Function secret sharing for mixed-mode and fixed-point secure computation*](https://www.microsoft.com/en-us/research/wp-content/uploads/2021/01/FSS.pdf) | Offset functions of the form $g(x+r)$ occur explicitly in secure computation. Here the row family is represented by encrypted scalar coordinates under a fresh key. |
| [Müller-Olm and Seidl, *A note on Karr's algorithm*](https://www.uni-muenster.de/imperia/md/content/informatik/agmueller-olm/publications/icalp04.pdf) | Propagating affine information is a classical program-analysis technique. The restriction on the decoder makes the dimension of the propagated hull an exact width in this model. |
| [Chen, *Optimizing relinearization in circuits for homomorphic encryption*](https://arxiv.org/abs/1711.06319) | Placement of relinearization has been studied for lattice ciphertexts. The metric in this draft counts encrypted scalar functions at fixed boundaries. |
| [Dowerah and Krishnaswamy, *Fully homomorphic encryption based on multivariate polynomial evaluation*](https://arxiv.org/abs/1910.06270) | This proposal uses multivariate polynomial evaluation and identifies LWE as its security assumption. |
| [Liu, Lu and Yang on polynomial generators](https://cs.brown.edu/people/fl10/paper/mqprg.pdf) and [Huang, Liu and Yang on multivariate quadratic assumptions](https://homepage.iis.sinica.edu.tw/papers/byyang/13411-F.pdf) | A distributional assumption must specify the map family, dimension and number of samples. The paper keeps its own conditional statement separate. |
| [Stinson, *Universal hash families and the leftover hash lemma*](https://cs.uwaterloo.ca/~dstinson/papers/leftoverhash.pdf) | The statistical bound is a standard application of universal hashing. |

## What to compare

The claim concerns encrypted widths under a specific, simultaneous local correctness rule. The most informative comparison uses the same private offset and target polynomial in all three schedules. Section 6 determines what a joint affine switch retains, derives the balanced recurrence and compares it to both a fused table and an affine switch of the intermediate forms. We did not identify this combination of results in the references above. Related work under other terminology may exist.
