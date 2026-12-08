# The Pythagorean theorem in Lean 4, explained for humans

This repository contains a complete Lean 4 proof of the Pythagorean theorem
for a right triangle in the coordinate plane, plus a plain English
explanation of the proof and a beginner introduction to Lean itself.

The proof is in [`Pythagoras.lean`](Pythagoras.lean). It compiles with no
errors, contains no `sorry`, and introduces no new axioms. It also does not
simply quote a ready made Pythagorean theorem from Mathlib. The argument is
carried out in coordinates, in the open, so that each mathematical step can
be matched to a few lines of code.

## Contents

1. [The statement](#1-the-statement)
2. [How to check the proof yourself](#2-how-to-check-the-proof-yourself)
3. [Walkthrough of the proof](#3-walkthrough-of-the-proof)
4. [Lean for beginners](#4-lean-for-beginners)
5. [Where Lean is used beyond this](#5-where-lean-is-used-beyond-this)

## 1. The statement

Take three points `A`, `B`, and `C` in the plane, and suppose the angle at
`C` is a right angle. Then the squared length of the hypotenuse `AB` equals
the sum of the squared lengths of the legs `AC` and `BC`. In the familiar
shorthand, if the legs have lengths `a` and `b` and the hypotenuse has
length `c`, then `a^2 + b^2 = c^2`.

Two choices in the formal statement are worth explaining before any code.

First, everything is stated with squared distances. The theorem is about
squared lengths, so using squared distances from the start avoids square
roots entirely. Nothing is lost: the squared distance from `P = (x1, y1)` to
`Q = (x2, y2)` is `(x1 - x2)^2 + (y1 - y2)^2`, which is the ordinary
distance formula with the final square root left off.

Second, the right angle is expressed with a dot product. The displacement
from `C` to `A` and the displacement from `C` to `B` are the two leg
directions. Two vectors are perpendicular exactly when their dot product is
zero, so "the angle at `C` is right" becomes the equation
`dot (sub A C) (sub B C) = 0`. This is the standard bridge between geometry
and algebra: a geometric condition (perpendicular) becomes an equation that
algebra can use.

Here is the main theorem, exactly as it appears in the file:

```lean
theorem pythagorean (A B C : Point)
    (h_right : dot (sub A C) (sub B C) = 0) :
    distSq A B = distSq A C + distSq B C
```

Read it as a sentence: "For all points `A`, `B`, and `C`, if the dot product
of the leg vectors is zero (the hypothesis, named `h_right`), then the
squared hypotenuse length equals the sum of the squared leg lengths."

The file also proves the textbook form as a corollary. With the right angle
at the origin, one leg endpoint at `(a, 0)` and the other at `(0, b)`, the
squared hypotenuse length is `a^2 + b^2`:

```lean
theorem pythagorean_legs (a b : ℝ) :
    distSq (a, 0) (0, b) = a ^ 2 + b ^ 2
```

A concrete sanity check closes the file: the squared distance from `(3, 0)`
to `(0, 4)` is `25`, matching `3^2 + 4^2 = 9 + 16 = 25`.

## 2. How to check the proof yourself

Versions used for the verified build in this repository:

- Lean: `4.36.0 (commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9)`
- Mathlib: `v4.36.0 (commit fc4f59e577feb1a4956671bc04ac18aaaf8cd842)` (pinned by commit in `lake-manifest.json`)
- Lake: `5.0.0-src+611c117 (Lean version 4.36.0)`

The exact commands, from a fresh clone, are:

```sh
git clone https://github.com/feymarl2/pythagoras-lean.git
cd pythagoras-lean
lake exe cache get   # download prebuilt Mathlib, so nothing big compiles locally
lake build           # check the proof
```

`lake build` succeeding with no errors means Lean's kernel has accepted
every step of the proof. The build also prints the output of two
`#print axioms` commands at the end of `Pythagoras.lean`. For this file they
report only Lean's standard axioms (`propext`, `Classical.choice`, and
`Quot.sound`), which come from the logic and from the construction of the
real numbers. Crucially, `sorryAx` is absent. That absence is the machine
checked guarantee that no part of the proof was skipped with `sorry`, the
placeholder that lets a Lean file pretend a step is done.

If you only want to check the single file after fetching dependencies, this
also works:

```sh
lake env lean Pythagoras.lean
```

## 3. Walkthrough of the proof

This section follows the code in order. It assumes high school geometry and
basic algebra, and no Lean.

### Step 0: names for points, squared distance, and dot product

The file first gives short names to the three ingredients:

```lean
abbrev Point := ℝ × ℝ

def distSq (P Q : Point) : ℝ :=
  (P.1 - Q.1) ^ 2 + (P.2 - Q.2) ^ 2

def dot (u v : Point) : ℝ :=
  u.1 * v.1 + u.2 * v.2

def sub (P Q : Point) : Point :=
  (P.1 - Q.1, P.2 - Q.2)
```

A point is a pair of real numbers. `P.1` means the first coordinate of `P`
and `P.2` means the second. `distSq P Q` is the squared distance formula.
`dot u v` multiplies matching coordinates and adds the results.
`sub P Q` is the displacement vector from `Q` to `P`, computed coordinate by
coordinate. These are definitions, not theorems: they just fix notation so
the statement of the theorem reads like mathematics instead of raw
coordinate soup.

### Step 1: the key identity, true for every triangle

The heart of the proof is one identity that needs no right angle at all.
For any three points `A`, `B`, and `C`:

```text
distSq A B = distSq A C + distSq B C - 2 * dot (sub A C) (sub B C)
```

Why is this true? Write `u` for the displacement from `C` to `A` and `v`
for the displacement from `C` to `B`. The displacement from `B` to `A` is
then `u - v`, coordinate by coordinate. Squaring and adding coordinates
gives `|u - v|^2 = |u|^2 + |v|^2 - 2 (u . v)`, where `|u|^2` is the squared
length of `u` and `u . v` is the dot product. That is exactly the identity
above, since `|u|^2` is `distSq A C`, `|v|^2` is `distSq B C`, and
`|u - v|^2` is `distSq A B`.

A reader who has met the law of cosines will recognize this identity. It is
the law of cosines in dot product clothing: the extra term
`-2 * dot (sub A C) (sub B C)` measures how far the angle at `C` is from
being right. When the angle is acute the dot product is positive and the
hypotenuse side is shorter than Pythagoras would predict. When the angle is
obtuse the dot product is negative and that side is longer. Pythagoras is
the borderline case where the correction term is exactly zero.

In Lean this identity is introduced with `have`, which means "here is an
intermediate fact, and here is its proof":

```lean
have key :
    distSq A B
      = distSq A C + distSq B C - 2 * dot (sub A C) (sub B C) := by
  unfold distSq dot sub
  ring
```

The tactic `unfold` replaces `distSq`, `dot`, and `sub` by their coordinate
definitions, so both sides become explicit polynomials in the six
coordinates of `A`, `B`, and `C`. The tactic `ring` then verifies that the
two polynomials are equal by the ordinary laws of algebra: expanding
squares such as `(x - z)^2`, collecting like terms, and cancelling. This is
precisely the expansion a student would do by hand on paper. The difference
is that `ring` cannot make a sign error, and Lean rechecks its work.

### Step 2: the right angle deletes the correction term

Now the hypothesis enters. `h_right` says the dot product of the two leg
vectors is `0`, which is the algebraic form of "the angle at `C` is a right
angle". The rest of the proof is two lines:

```lean
rw [key, h_right]
ring
```

The tactic `rw` means "rewrite". First it rewrites the goal using `key`, so
the goal `distSq A B = distSq A C + distSq B C` becomes
`distSq A C + distSq B C - 2 * dot (sub A C) (sub B C)
  = distSq A C + distSq B C`.
Then it rewrites using `h_right`, replacing that dot product by `0`. The
goal is now `distSq A C + distSq B C - 2 * 0 = distSq A C + distSq B C`,
and `ring` closes this last bit of arithmetic. That is the whole proof:
expand, isolate the correction term, and watch the right angle hypothesis
annihilate it.

### Step 3: the `a^2 + b^2 = c^2` corollary

The corollary places the triangle with its right angle at the origin and
its legs along the axes: `A = (a, 0)`, `B = (0, b)`, `C = (0, 0)`. The
proof first checks perpendicularity directly. The leg vectors are `(a, 0)`
and `(0, b)`, and their dot product is `a * 0 + 0 * b = 0`, which `ring`
verifies after unfolding. Then the main theorem is applied to these three
points, giving an equation between squared distances. Unfolding `distSq` in
that equation turns the leg terms into `(a - 0)^2 + (0 - 0)^2` and
`(0 - 0)^2 + (b - 0)^2`, and `linear_combination` finishes by checking that
the goal follows from that equation by ring arithmetic alone. So the
corollary adds no new geometry. It is the main theorem read in the most
familiar position, plus bookkeeping.

### What the proof does and does not assume

The proof assumes the coordinate model of the plane: points are pairs of
real numbers, squared distance is given by the distance formula, and
perpendicularity is detected by the dot product. Within that model the
argument is complete and elementary. It does not assume the Pythagorean
theorem anywhere, and it does not import any Mathlib result about triangles,
angles, or inner product spaces. The only Mathlib ingredients are the real
numbers themselves and general purpose tactics (`ring`, `norm_num`, and
`linear_combination`) that check algebraic identities.

## 4. Lean for beginners

### What a proof assistant is

Lean 4 is a proof assistant: a programming language in which you can state
mathematical claims precisely and then build proofs that the computer checks
line by line. An ordinary program computes values, such as a number or a
list. A Lean proof computes evidence that a statement is true. If any step
is wrong, missing, or hand wavy, Lean refuses to accept the file. There is
no partial credit and no "the idea is clear enough". That strictness is the
point. A finished Lean proof is a certificate that another person, or
another computer, can recheck from scratch without trusting the author.

### Types and propositions

Everything in Lean has a type, which says what kind of thing it is. In this
file, `a : ℝ` says that `a` is a real number, `A : Point` says that `A` is
a point of the plane, and `distSq A B : ℝ` says that a squared distance is
again a real number. The colon is read as "has type".

The distinctive idea is that propositions, meaning mathematical statements,
are also types. The statement `distSq A B = distSq A C + distSq B C` is a
type, and a proof of the theorem is a value whose type is that proposition.
Proving a theorem means constructing such a value. This is often summarized
as "propositions as types, proofs as programs". A hypothesis such as
`h_right : dot (sub A C) (sub B C) = 0` is a value of the proposition type
on the right of the colon, handed to the proof as an ingredient it may use.

### Tactics

Writing proofs as raw values would be painful, so Lean provides tactics:
commands that transform the current goal step by step. A tactic proof reads
like a recipe. `unfold` expands a definition. `rw` rewrites the goal using
an equation. `have` pauses to establish an intermediate fact. `ring` proves
identities that follow from the laws of commutative rings, which covers
most school algebra. `norm_num` proves concrete numerical facts such as
`3^2 + 4^2 = 25` by computation. Each tactic either makes progress toward
the goal or fails loudly. At no point can a tactic quietly assert something
false, because of the kernel check described next.

### The kernel: why tactics cannot cheat

Tactics are allowed to be complicated, clever, and even buggy, because they
are not trusted. When a tactic proof finishes, Lean has assembled a complete
proof term, a fully explicit object recording every inference. A small,
separate component called the kernel then checks that proof term against
the statement, using only a short list of basic rules of logic and
computation. If the check passes, the theorem is accepted. If a tactic had
a bug and produced a bogus proof term, the kernel would reject it. This
design keeps the trusted core tiny while letting the tactic layer be as
powerful as programmers want. The `#print axioms` command used in this
repository reports exactly which foundational assumptions a theorem rests
on, so a reader can confirm that no hidden assumption, and no `sorry`,
snuck in.

### What Mathlib is

Mathlib is the large community library of mathematics formalized in Lean. It
contains definitions and proved theorems covering algebra, analysis,
geometry, number theory, probability, and much more, all checked by the
same kernel. Building on Mathlib means a new proof can start from verified
results instead of from raw logic. This repository uses only a small corner
of Mathlib: the real numbers and a few algebra tactics. That is deliberate.
The task asked for a proof that shows real steps rather than quoting a
finished theorem, so the geometry is done by hand here, on top of Mathlib's
verified foundations.

## 5. Where Lean is used beyond this

**Research mathematics.** Formalization projects have verified major
research level results in Lean, including work connected to perfectoid
spaces and the liquid tensor experiment, and large collaborative efforts are
formalizing parts of Fermat's Last Theorem and other deep theories. The
value is not only correctness. A formal library makes definitions precise,
exposes hidden assumptions, and lets many people build on a result with
confidence.

**Verifying software and hardware.** The same machinery that checks a
geometry proof can check that a program meets its specification, that a
compiler preserves meaning, or that a hardware design behaves as intended.
Lean is used in industry settings for verified code and for reasoning about
systems where a bug is expensive, and its sibling proof assistants have
long track records in operating systems, compilers, and processors.

**Cryptography.** Cryptographic protocols and implementations are unforgiving
of small errors. Formal proofs can establish that an algorithm computes the
right function, that an implementation matches its specification, or that a
protocol satisfies a stated security property under stated assumptions. Lean
and related tools are used to verify cryptographic code and mathematics
where testing alone cannot cover the input space.

**AI theorem proving.** Lean has become a central environment for AI systems
that search for proofs. Because the kernel gives a definitive yes or no on
every attempted proof, it provides a perfect reward signal for training and
evaluating models, and systems built on Lean have solved olympiad style
problems and assisted with research level formalization. The human role
shifts toward choosing statements, supplying ideas, and checking that the
formal statement says what was intended.

**Teaching.** In the classroom, Lean gives immediate, impartial feedback:
a proof is accepted or it is not, and the error messages point at the exact
step that fails. Students learn that a proof is a chain of justified steps
rather than a persuasive paragraph, and interactive exercises can be graded
automatically without weakening the standard.

The common thread is trust that can be rechecked. Whether the object is a
triangle, a compiler, or a cryptographic protocol, a Lean proof turns "I
believe this is correct" into "here is a certificate, check it yourself".
