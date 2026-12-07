/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module

public import Mathlib

/-!
# Main theorem

Let M be any monic polynomial over F₃, let ℓ be any natural number,
and let χ be any nontrivial complex-valued character of the product
of the unit group of F₃[t]/(M) and the group of truncated leading
coefficients 1 + u F₃[u]/(u^(ℓ+1)). There exists a finite list of complex
numbers α of length at most deg M + ℓ − 1, with natural-number
subtraction, such that each |α| is at most √3. For every natural number
n, including zero, the coefficient of z^n in the product of (1 − αz)
over the list is the sum of the extended character values over all
monic polynomials P of degree n. The value is zero if the class of P
modulo M is a nonunit. Otherwise it is χ evaluated on that class and
the truncation modulo u^(ℓ+1) of u^n P(1/u).

Lean uses `ZMod 3` for the field with three elements. The hypothesis `M.Monic` says that the modulus is monic, and `χ ≠ 1` excludes the trivial character. The type `HayesCharacters.MomentBounds.FullBoxChar` uses the finite residue units and the truncated units with constant coefficient one. In the length bound, subtraction of one is natural-number subtraction, so the bound equals the maximum of `deg M + ℓ − 1` and zero.

For every natural degree, including zero, Lean equates the corresponding coefficient of `HayesCharacters.inverseRootPolynomial` to a sum over `HayesCharacters.monics` in that degree. The weight `HayesCharacters.MomentBounds.fullBoxValue` evaluates the residue class and the truncated reverse polynomial and is zero on nonunit residues.
-/

@[expose] public section

open Polynomial
open scoped BigOperators

namespace HayesCharacters

noncomputable section

variable (K : Type*) [Field K] [Fintype K]

abbrev Poly := Polynomial K
abbrev Residue (M : Poly K) := Poly K ⧸ Ideal.span {M}
abbrev DirichletChar (M : Poly K) := AddChar (Additive (Residue K M)ˣ) ℂ
abbrev HayesChar (M : Poly K) := AddChar (Additive (Residue K M)ˣ × K) ℂ

def monics (n : ℕ) : Finset (Poly K) := by
  classical
  exact Finset.univ.image (fun a : Fin n → K => X ^ n + ∑ i : Fin n, monomial i (a i))

def primes (j : ℕ) : Finset (Poly K) := by
  classical
  exact (monics K j).filter Irreducible

end

noncomputable section

def inverseRootPolynomial (roots : List ℂ) : Polynomial ℂ :=
  (roots.map (fun α => (1 : Polynomial ℂ) - C α * X)).prod

end

namespace MomentBounds

noncomputable section

variable (K : Type*) [Field K] [Fintype K]

abbrev Truncated (ell : ℕ) := Residue K ((X : Poly K) ^ (ell + 1))

abbrev truncMk (ell : ℕ) : Poly K →+* Truncated K ell := Ideal.Quotient.mk _

def constant (ell : ℕ) : Truncated K ell →+* K :=
  Ideal.Quotient.lift _ Polynomial.constantCoeff (by
    intro f hf
    obtain ⟨g, rfl⟩ := Ideal.mem_span_singleton.mp hf
    rw [map_mul, map_pow]
    simp)

@[simp] theorem constant_mk (ell : ℕ) (f : Poly K) :
    constant K ell (truncMk K ell f) = f.coeff 0 := rfl

private def constSection (ell : ℕ) : K →+* Truncated K ell :=
  (truncMk K ell).comp Polynomial.C

@[simp] private theorem constant_section (ell : ℕ) (a : K) :
    constant K ell (constSection K ell a) = a := by simp [constSection]

private theorem trunc_nilpotent (ell : ℕ) {a : Truncated K ell}
    (ha : constant K ell a = 0) : IsNilpotent a := by
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨g, rfl⟩ := Polynomial.X_dvd_iff.mpr ha
  use ell + 1
  rw [map_mul, mul_pow, ← map_pow]
  rw [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp)), zero_mul]

theorem trunc_isUnit (ell : ℕ) {a : Truncated K ell}
    (ha : constant K ell a = 1) : IsUnit a := by
  have hnil : IsNilpotent (a - 1) := trunc_nilpotent K ell (by simp [ha])
  simpa using hnil.isUnit_add_right_of_commute (isUnit_one : IsUnit (1 : Truncated K ell))
    (Commute.all _ _)

def TopGroup (ell : ℕ) : Subgroup (Truncated K ell)ˣ :=
  (Units.map (constant K ell).toMonoidHom).ker

abbrev Top (ell : ℕ) := ↥(TopGroup K ell)

def topOfConstOne (ell : ℕ) (a : Truncated K ell)
    (ha : constant K ell a = 1) : Top K ell :=
  ⟨(trunc_isUnit K ell ha).unit, Units.ext (by simpa using ha)⟩

@[simp] private theorem topOfConstOne_val (ell : ℕ) (a : Truncated K ell)
    (ha : constant K ell a = 1) :
    ((topOfConstOne K ell a ha).val : Truncated K ell) = a := IsUnit.unit_spec _

private theorem constant_top (ell : ℕ) (a : Top K ell) :
    constant K ell (a.val : Truncated K ell) = 1 :=
  congrArg Units.val a.property

private def TopFiber (ell : ℕ) := {a : Truncated K ell // constant K ell a = 1}

private def topEquivFiber (ell : ℕ) : Top K ell ≃ TopFiber K ell where
  toFun a := ⟨a.val.val, constant_top K ell a⟩
  invFun a := topOfConstOne K ell a.val a.property
  left_inv a := Subtype.ext (Units.ext (topOfConstOne_val K ell _ _))
  right_inv a := Subtype.ext (topOfConstOne_val K ell a.val a.property)

private def truncEquiv (ell : ℕ) : Truncated K ell ≃ K × TopFiber K ell where
  toFun a := ⟨constant K ell a,
    ⟨a - constSection K ell (constant K ell a) + 1, by simp⟩⟩
  invFun p := p.2.val - 1 + constSection K ell p.1
  left_inv a := by
    change a - constSection K ell (constant K ell a) + 1 - 1 +
      constSection K ell (constant K ell a) = a
    abel
  right_inv p := by
    have h : constant K ell (p.2.val - 1 + constSection K ell p.1) = p.1 := by
      simp [p.2.property]
    apply Prod.ext
    · exact h
    · apply Subtype.ext
      change p.2.val - 1 + constSection K ell p.1 -
        constSection K ell (constant K ell (p.2.val - 1 + constSection K ell p.1)) + 1 = p.2.val
      rw [h]
      abel

theorem top_card (ell : ℕ) : Nat.card (Top K ell) = Fintype.card K ^ ell := by
  have h : Nat.card (Truncated K ell) = Fintype.card K ^ (ell + 1) := by
    change Nat.card (AdjoinRoot ((X : Poly K) ^ (ell + 1))) = _
    rw [Nat.card_congr (AdjoinRoot.powerBasisAux' (monic_X_pow (ell + 1))).equivFun.toEquiv]
    simp [Nat.card_eq_fintype_card]
  rw [Nat.card_congr (truncEquiv K ell), Nat.card_prod, Nat.card_eq_fintype_card,
    pow_succ', ← Nat.card_congr (topEquivFiber K ell)] at h
  exact Nat.eq_of_mul_eq_mul_left Fintype.card_pos h

/-- The leading coefficient is normalized to one on the monic source. -/
def topClass (ell : ℕ) (P : Poly K) (hP : P.Monic) : Top K ell :=
  topOfConstOne K ell (truncMk K ell P.reverse) (by simp [hP.leadingCoeff])

theorem topClass_mul (ell : ℕ) (P Q : Poly K) (hP : P.Monic) (hQ : Q.Monic) :
    topClass K ell (P * Q) (hP.mul hQ) = topClass K ell P hP * topClass K ell Q hQ := by
  apply Subtype.ext
  apply Units.ext
  change ((topClass K ell (P*Q) (hP.mul hQ)).val : Truncated K ell) =
    ((topClass K ell P hP).val : Truncated K ell) * ((topClass K ell Q hQ).val : Truncated K ell)
  simp [topClass, Polynomial.reverse_mul_of_domain]

theorem topClass_eq_iff (ell : ℕ) (P Q : Poly K) (hP : P.Monic) (hQ : Q.Monic) :
    topClass K ell P hP = topClass K ell Q hQ ↔
      ∀ i ≤ ell, P.reverse.coeff i = Q.reverse.coeff i := by
  have h : topClass K ell P hP = topClass K ell Q hQ ↔
      truncMk K ell P.reverse = truncMk K ell Q.reverse := by
    constructor
    · intro he
      simpa only [topClass, topOfConstOne_val] using congrArg (fun u : Top K ell => u.val.val) he
    · intro he
      apply Subtype.ext
      apply Units.ext
      simpa [topClass] using he
  rw [h, ← sub_eq_zero, ← map_sub, Ideal.Quotient.eq_zero_iff_mem,
    Ideal.mem_span_singleton, Polynomial.X_pow_dvd_iff]
  simp only [coeff_sub, sub_eq_zero, Nat.lt_succ_iff]

abbrev FullBoxChar (M : Poly K) (ell : ℕ) :=
  AddChar (Additive ((Residue K M)ˣ × Top K ell)) ℂ

def fullBoxValue {M : Poly K} {ell : ℕ} (χ : FullBoxChar K M ell) (P : Poly K) : ℂ := by
  classical
  let r := Ideal.Quotient.mk (Ideal.span {M}) P
  exact if hP : P.Monic then if hr : IsUnit r then
    χ (Additive.ofMul (hr.unit, topClass K ell P hP)) else 0 else 0

def WeilHayesF3Le : Prop :=
  ∀ (M : Poly (ZMod 3)), M.Monic → ∀ (ell : ℕ) (χ : FullBoxChar (ZMod 3) M ell), χ ≠ 1 →
    ∃ roots : List ℂ, roots.length ≤ M.natDegree + ell - 1 ∧
      (∀ α ∈ roots, ‖α‖ ≤ Real.sqrt 3) ∧
      ∀ n, (inverseRootPolynomial roots).coeff n =
        ∑ P ∈ monics (ZMod 3) n, fullBoxValue (ZMod 3) χ P

end
end MomentBounds

noncomputable section

/--
Let M be any monic polynomial over F₃, let ℓ be any natural number,
and let χ be any nontrivial complex-valued character of the product
of the unit group of F₃[t]/(M) and the group of truncated leading
coefficients 1 + u F₃[u]/(u^(ℓ+1)). There exists a finite list of complex
numbers α of length at most deg M + ℓ − 1, with natural-number
subtraction, such that each |α| is at most √3. For every natural number
n, including zero, the coefficient of z^n in the product of (1 − αz)
over the list is the sum of the extended character values over all
monic polynomials P of degree n. The value is zero if the class of P
modulo M is a nonunit. Otherwise it is χ evaluated on that class and
the truncation modulo u^(ℓ+1) of u^n P(1/u).
-/
theorem weilHayes_moment_bound : MomentBounds.WeilHayesF3Le := by
  sorry

end
end HayesCharacters
