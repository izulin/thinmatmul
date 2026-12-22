import SeedDiagonal
import StraightFlatten
import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import Mathlib.LinearAlgebra.Matrix.ToLin

/-! Exact rank and border rank for a fixed width exponent below 1/2.
The upper bound uses the universal circuit, uniformly over fields. -/
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 4800
namespace ThinMatmul.Border
open Real Filter Topology Straight Cascade
noncomputable section
universe u

open Polynomial in
/-- Fix one output column. The corresponding flattening is the identity
to leading order, so any polynomial formula has at least a*b terms. -/
theorem Ranked.area {K : Type u} [Field K] {a b c r : ℕ}
    (h : Ranked r (multiplication K a b c)) (hc : 0 < c) : a*b ≤ r := by
  obtain ⟨f,g,z,s,lead⟩ := Ranked.iff.mp h
  let k : Fin c := ⟨0,hc⟩
  let A : Matrix (Fin r) (Grid a b) K[X] := fun q j => g (j.2,k) q * z (j.1,k) q
  let B : Matrix (Grid a b) (Fin r) K[X] := fun i q => f i q
  have entry (i j : Grid a b) :
      Lead s ((B*A) i j) (if i = j then 1 else 0) := by
    rw [Matrix.mul_apply]
    simpa [B, A, mul_assoc, multiplication, Prod.ext_iff] using
      lead i (j.2,k) (j.1,k)
  unfold Lead Agree at entry
  choose p hp using entry
  let U : Matrix (Grid a b) (Grid a b) K[X] := 1 + (X : K[X]) • Matrix.of p
  have factor : B*A = (X : K[X])^s • U := by
    ext i j : 1
    rw [hp]
    simp [U, Matrix.one_apply, pow_succ, mul_add, mul_assoc, apply_ite C]
  have unit : (evalRingHom (0:K)).mapMatrix U = 1 := by
    ext i j
    by_cases e : i = j <;> simp [RingHom.mapMatrix_apply, U, Matrix.one_apply, e]
  have nz : U.det ≠ 0 := by
    intro e
    have eq := (evalRingHom (0:K)).map_det U
    rw [unit, e, map_zero, Matrix.det_one] at eq
    exact zero_ne_one eq
  have inj : Function.Injective (B*A).mulVec := by
    apply Matrix.mulVec_injective_of_det_ne_zero
    rw [factor, Matrix.det_smul]
    exact mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ X_ne_zero)) nz
  have ha : Function.Injective A.mulVecLin := by
    intro x y eq
    apply inj
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    exact congrArg B.mulVec eq
  simpa [Grid] using card_le_of_injective K[X] A.mulVecLin ha

/-- For each fixed exponent below 1/2, both ranks are (1+o(1))N².
The same term budget works over all fields, including finite fields. -/
theorem fixed_rank {β ν : ℝ} (lo : 0 ≤ β) (hi : β < 1/2) (extra : 0 < ν) :
    ∀ᶠ N : ℕ in atTop, ∃ r : ℕ, N^2 ≤ r ∧ (r:ℝ) ≤ (1+ν)*(N:ℝ)^2 ∧
      ∀ (F : Type u) [Field F], let T := multiplication F N N ⌊(N:ℝ)^β⌋₊
        ExactTerms r T ∧ Ranked r T ∧ ∀ t, Ranked t T → N^2 ≤ t := by
  let ε := 1/2-β
  obtain ⟨R,H,_,hh,cost⟩ := Cascade.universal_thin.{0,0,0}
  let C := 4*(2:ℝ)^(R*penalty ε)
  have hp : 0 < ε := sub_pos.mpr hi
  have lim : Tendsto (fun n : ℕ => C * (n:ℝ)^(-(ε^3/H))) atTop (𝓝 0) := by
    have h := ((tendsto_rpow_neg_atTop (by positivity : 0 < ε^3/H)).comp
      (tendsto_natCast_atTop_atTop (R:=ℝ))).const_mul C
    rw [mul_zero] at h
    exact h
  filter_upwards [eventually_ge_atTop 2, lim.eventually (gt_mem_nhds extra)] with N hn small
  have big : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have pos : 0 < ⌊(N:ℝ)^β⌋₊ := Nat.floor_pos.mpr (Real.one_le_rpow big lo)
  obtain ⟨P,ok,_,_,bound⟩ := cost β lo hi N hn
  obtain ⟨Q,v,eq,_⟩ := Bilinear.transpose ok
  refine ⟨P.products,by rw [sq]; exact output_rank ok pos,?_,?_⟩
  · rw [mul_comm (1+ν)]
    exact bound.trans (mul_le_mul_of_nonneg_left (add_le_add_right small.le _) (by positivity))
  · intro F inst
    have p := exact_terms (decompose F v)
    rw [eq] at p
    exact ⟨p,p.ranked,fun t h => by rw [sq]; exact h.area pos⟩

/-- Lemma 3.1 with independent tolerances for the width and term count. -/
theorem border_seed {η ν : ℝ} (lo : 0 < η) (hi : η < 1/2) (extra : 0 < ν) :
    ∀ᶠ b : ℕ in atTop, ∃ k r : ℕ, (b:ℝ)^(1/2-η) ≤ k ∧
      (k:ℝ) ≤ (b:ℝ)^(1/2:ℝ) ∧ k ≤ b ∧ b^2 ≤ r ∧ (r:ℝ) ≤ (1+ν)*(b:ℝ)^2 ∧
      ∀ (F : Type u) [Field F], ExactTerms r (multiplication F b b k) ∧
        Ranked r (multiplication F b b k) := by
  let β := (1:ℝ)/2-η/2
  have rank := fixed_rank.{u} (β:=β) (by unfold β; linarith) (by unfold β; linarith) extra
  have large : Tendsto (fun n : ℕ => (n:ℝ)^(η/2)) atTop atTop :=
    (tendsto_rpow_atTop (by positivity : 0 < η/2)).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 2, large.eventually (eventually_ge_atTop 2),
    rank] with b hb grow result
  have big : (1:ℝ) ≤ b := by exact_mod_cast (show 1 ≤ b by omega)
  have base : 0 < (b:ℝ) := by linarith
  let k := ⌊(b:ℝ)^β⌋₊
  have lower : (b:ℝ)^(1/2-η) ≤ k := by
    have pow : (b:ℝ)^β = (b:ℝ)^(1/2-η)*(b:ℝ)^(η/2) := by
      rw [← Real.rpow_add base]
      congr 1
      unfold β;ring
    have low := Real.one_le_rpow big (show 0 ≤ (1:ℝ)/2-η by linarith)
    have p : (b:ℝ)^β < k + (1:ℝ) := Nat.lt_floor_add_one _
    nlinarith [mul_nonneg (sub_nonneg.mpr low) (sub_nonneg.mpr grow)]
  have upper : (k:ℝ) ≤ (b:ℝ)^(1/2:ℝ) :=
    (Nat.floor_le (by positivity)).trans (Real.rpow_le_rpow_of_exponent_le big (by unfold β;linarith))
  have le : k ≤ b := by
    apply Nat.cast_le (α:=ℝ) |>.mp
    exact upper.trans (Real.rpow_le_self_of_one_le big (by norm_num))
  obtain ⟨r,area,bound,all⟩ := result
  exact ⟨k,r,lower,upper,le,area,bound,fun F _ =>
    ⟨(all F).1,(all F).2.1⟩⟩
end
end ThinMatmul.Border
