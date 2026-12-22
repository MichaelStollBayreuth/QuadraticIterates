/-
Copyright (c) 2026 Michael Stoll. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Stoll
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Products over a filtered finset, indexed by the finset as a type

Auxiliary material for the formalization of M. Stoll, *Galois groups over ℚ of some iterated
polynomials*, Arch. Math. 59 (1992), 239-244; upstreaming candidates for Mathlib.
-/

@[expose] public section

namespace Finset

variable {ι M : Type*} [CommMonoid M]

@[to_additive]
theorem prod_filter_coe_sort (s : Finset ι) (p : ι → Prop) [DecidablePred p] (f : ι → M) :
    ∏ x : ↥s with p x.val, f x = ∏ x ∈ s with p x, f x := by
  rw [prod_filter, prod_filter, prod_coe_sort s fun x ↦ if p x then f x else 1]

end Finset
