import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination

/-!
# The Pythagorean theorem in Lean 4

This file proves the Pythagorean theorem for a right triangle in the
coordinate plane. It does not quote a ready made Pythagorean theorem from
Mathlib. Instead it expands the squared distances in coordinates, isolates
the one extra term that measures failure of perpendicularity, and then uses
the right angle hypothesis to delete that term.

Reading guide for the notation:

* `ℝ` is the type of real numbers.
* A point of the plane is a pair `(x, y)` of real numbers, so its type is
  `ℝ × ℝ`. For a point `P`, `P.1` is its first coordinate and `P.2` is its
  second coordinate.
* `distSq P Q` is the squared distance from `P` to `Q`. We work with squared
  distances throughout, because the theorem is exactly a statement about
  squared lengths, and this avoids square roots completely.
* `dot u v` is the dot product of two displacement vectors `u` and `v`.
  Two nonzero vectors are perpendicular exactly when their dot product is
  zero. That is how the right angle is expressed here.
-/

/-- A point in the Euclidean plane, given by its two real coordinates. -/
abbrev Point := ℝ × ℝ

/-- Squared distance between two points.

If `P = (x₁, y₁)` and `Q = (x₂, y₂)`, this is
`(x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2`, the usual distance formula before taking
a square root. -/
def distSq (P Q : Point) : ℝ :=
  (P.1 - Q.1) ^ 2 + (P.2 - Q.2) ^ 2

/-- Dot product of two displacement vectors, coordinate by coordinate. -/
def dot (u v : Point) : ℝ :=
  u.1 * v.1 + u.2 * v.2

/-- Displacement vector from `Q` to `P`, that is, `P - Q` coordinatewise. -/
def sub (P Q : Point) : Point :=
  (P.1 - Q.1, P.2 - Q.2)

/--
**Pythagorean theorem, coordinate form.**

Let `A`, `B`, and `C` be points in the plane, and suppose the angle at `C`
is a right angle. The right angle is written algebraically as

`dot (sub A C) (sub B C) = 0`,

which says that the displacement from `C` to `A` is perpendicular to the
displacement from `C` to `B`.

Then the squared length of the hypotenuse `AB` equals the sum of the squared
lengths of the two legs `AC` and `BC`:

`distSq A B = distSq A C + distSq B C`.
-/
theorem pythagorean (A B C : Point)
    (h_right : dot (sub A C) (sub B C) = 0) :
    distSq A B = distSq A C + distSq B C := by
  -- Step 1: the key identity. For any three points, with no right angle
  -- assumed yet, expanding all three squared distances in coordinates gives
  --
  --   distSq A B
  --     = distSq A C + distSq B C - 2 * dot (sub A C) (sub B C).
  --
  -- The last term is the only obstruction to Pythagoras. Geometrically it
  -- is (up to the factor 2) the dot product of the two leg vectors, so it
  -- vanishes exactly when the legs are perpendicular.
  --
  -- In Lean, `have` introduces this intermediate fact. The tactic after
  -- `:= by` proves it: `unfold` replaces `distSq`, `dot`, and `sub` by their
  -- coordinate definitions, and `ring` then checks the resulting identity
  -- in real numbers by the ordinary laws of algebra (expanding squares,
  -- collecting terms, cancelling). This is the same expansion a student
  -- would do by hand, only carried out mechanically and checked exactly.
  have key :
      distSq A B
        = distSq A C + distSq B C - 2 * dot (sub A C) (sub B C) := by
    unfold distSq dot sub
    ring
  -- Step 2: use the right angle. The hypothesis `h_right` says the dot
  -- product in the key identity is `0`. Rewriting with `key` first and then
  -- with `h_right` turns the goal into
  --
  --   distSq A C + distSq B C - 2 * 0 = distSq A C + distSq B C,
  --
  -- and `ring` closes that final piece of arithmetic.
  rw [key, h_right]
  ring

/--
**The familiar `a ^ 2 + b ^ 2 = c ^ 2` form, as a special case.**

Put the right angle at the origin `C = (0, 0)`, one leg endpoint at
`A = (a, 0)` on the horizontal axis, and the other at `B = (0, b)` on the
vertical axis. The two legs have lengths `|a|` and `|b|`. The theorem above
then says that the squared hypotenuse length `distSq A B` equals
`a ^ 2 + b ^ 2`.

This corollary is proved by applying `pythagorean`, not by repeating the
coordinate expansion. The only extra work is checking that the two axis
directions really are perpendicular, which is the `h_right` argument below.
-/
theorem pythagorean_legs (a b : ℝ) :
    distSq (a, 0) (0, b) = a ^ 2 + b ^ 2 := by
  -- The displacement from the origin to `(a, 0)` is `(a, 0)`, and the
  -- displacement from the origin to `(0, b)` is `(0, b)`. Their dot
  -- product is `a * 0 + 0 * b = 0`, so the angle at the origin is right.
  have h_right : dot (sub (a, 0) (0, 0)) (sub (0, b) (0, 0)) = 0 := by
    unfold dot sub
    ring
  -- Apply the main theorem with `A = (a, 0)`, `B = (0, b)`, `C = (0, 0)`.
  have h := pythagorean (a, 0) (0, b) (0, 0) h_right
  -- Now `h` says the squared hypotenuse equals the sum of the two squared
  -- leg lengths. Unfolding `distSq` in `h` gives
  -- `distSq (a, 0) (0, b) = (a - 0) ^ 2 + (0 - 0) ^ 2
  --                          + ((0 - 0) ^ 2 + (b - 0) ^ 2)`,
  -- and `ring` simplifies the right hand side to `a ^ 2 + b ^ 2` while
  -- also matching it against the goal.
  unfold distSq at h ⊢
  -- After unfolding, both sides are explicit polynomials in `a` and `b`;
  -- `linarith` is not needed, plain rewriting plus `ring_nf` style
  -- normalization via `linear_combination` uses `h` as the one ingredient.
  linear_combination h

/-- A concrete sanity check: the classic 3-4-5 triangle.

The squared distance from `(3, 0)` to `(0, 4)` is `25`, and indeed
`3 ^ 2 + 4 ^ 2 = 9 + 16 = 25`. The tactic `norm_num` verifies this closed
numerical statement by computation. -/
example : distSq (3, 0) (0, 4) = 25 := by
  unfold distSq
  norm_num

-- The next line is not part of the proof. It asks Lean to list every axiom
-- that the main theorem depends on. For this file the answer is only the
-- standard Lean axioms (`propext`, `Classical.choice`, and `Quot.sound`),
-- which come from the real numbers and the logic itself. In particular
-- the placeholder-axiom marker is absent, which is the marker Lean would
-- report if any part of the proof had been skipped with a placeholder.
#print axioms pythagorean
#print axioms pythagorean_legs
