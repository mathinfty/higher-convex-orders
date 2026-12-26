/-
Monotone paths for higher convex orders.
Lean 4.24.0 and Mathlib v4.24.0. All project declarations are included below.
-/
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Data.Real.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Topology.Order.Compact
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Order.Monotone
import Mathlib.Order.Zorn
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.Choose
import Mathlib.Tactic.FunProp
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Order.Fin.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.Group.ForwardDiff

/- 01   Defs -/

section

/-!
# Sums of truncated powers and higher convex order
-/

noncomputable section
namespace Brady

def hinge (q : ℕ) (t x : ℝ) : ℝ := (max (x-t) 0)^q

def slope (q : ℕ) (t x y : ℝ) : ℝ :=
  if t < x ∨ (t = x ∧ x < y) then (q : ℝ) * (x-t)^(q-1) else 0

def Phi {n : ℕ} (q : ℕ) (t : ℝ) (x : Fin n → ℝ) : ℝ := ∑ i, hinge q t (x i)

def HOrder {n : ℕ} (q : ℕ) (x y : Fin n → ℝ) : Prop :=
  ∀ t : ℝ, Phi q t x ≤ Phi q t y

def HigherOrder {n : ℕ} (k : ℕ) (x y : Fin n → ℝ) : Prop :=
  ∀ f : ℝ → ℝ, ContDiff ℝ k f → (∀ u, 0 ≤ iteratedDeriv k f u) →
    (∑ i, f (x i)) ≤ ∑ i, f (y i)

def Moments {n : ℕ} (q : ℕ) (x y : Fin n → ℝ) : Prop :=
  ∀ j : ℕ, j ≤ q → (∑ i, x i ^ j) = ∑ i, y i ^ j

def TN {m r : ℕ} (A : Matrix (Fin m) (Fin r) ℝ) : Prop :=
  ∀ (p : ℕ) (u : Fin p → Fin m) (v : Fin p → Fin r), StrictMono u → StrictMono v →
    0 ≤ (A.submatrix u v).det

def Supports {m r : ℕ} (A B : Matrix (Fin m) (Fin r) ℝ) : Prop :=
  ∀ (p : ℕ) (u : Fin p → Fin m) (v : Fin p → Fin r), StrictMono u → StrictMono v →
    0 < (A.submatrix u v).det → 0 < (B.submatrix u v).det

def alter {r : ℕ} (s : ℝ) (j : Fin r) : ℝ := s * (-1:ℝ)^j.val

def tangents {m n r : ℕ} (q : ℕ) (t : Fin m → ℝ) (x y : Fin n → ℝ)
    (G : Fin r → Finset (Fin n)) : Matrix (Fin m) (Fin r) ℝ :=
  Matrix.of fun i j => ∑ l ∈ G j, |y l - x l| * slope q (t i) (x l) (y l)

def secants {m n r : ℕ} (q : ℕ) (t : Fin m → ℝ) (x y : Fin n → ℝ)
    (G : Fin r → Finset (Fin n)) : Matrix (Fin m) (Fin r) ℝ :=
  Matrix.of fun i j => ∑ l ∈ G j, |hinge q (t i) (y l) - hinge q (t i) (x l)|

def Separated {n r : ℕ} (x y : Fin n → ℝ) (G : Fin r → Finset (Fin n)) : Prop :=
  ∀ j k : Fin r, j < k → ∀ l ∈ G j, ∀ d ∈ G k, max (x l) (y l) ≤ min (x d) (y d)

end Brady
end
end

/- 02   Blocks -/

section

/-!
# Alternating blocks of active coordinates

The two endpoint lists are increasing. The intervals swept out by
different sign blocks are disjoint apart from possible shared endpoints.
-/

noncomputable section
namespace Brady
open Finset

variable {n r : ℕ} {x y : Fin n → ℝ} {s : ℝ} {G : Fin r → Finset (Fin n)}

def signAt (x y : Fin n → ℝ) (i : Fin n) : ℝ := if x i < y i then 1 else -1

lemma signAt_cases (x y : Fin n → ℝ) (i : Fin n) :
    signAt x y i = 1 ∨ signAt x y i = -1 := by
  unfold signAt
  split <;> simp

lemma signAt_eq (x y : Fin n → ℝ) (i : Fin n) :
    y i - x i = signAt x y i * |y i - x i| := by
  unfold signAt
  split
  · next h => rw [abs_of_pos (sub_pos.mpr h),one_mul]
  · next h => rw [abs_of_nonpos (sub_nonpos.mpr (le_of_not_gt h)),neg_one_mul,neg_neg]

lemma alter_next {j k : Fin r} (hk : k.val = j.val + 1) : alter s k = -alter s j := by
  simp [alter,hk,pow_succ]

structure Blocks (x y : Fin n → ℝ) (S : Finset (Fin n))
    (s : ℝ) (G : Fin r → Finset (Fin n)) : Prop where
  part : ∀ i, i ∈ S ↔ ∃ j, i ∈ G j
  live : ∀ j, (G j).Nonempty
  ordered : ∀ j k : Fin r, j < k → ∀ i ∈ G j, ∀ l ∈ G k, i < l
  signs : ∀ j : Fin r, ∀ i ∈ G j, signAt x y i = alter s j

theorem group_signs (x y : Fin n → ℝ) (S : Finset (Fin n)) (hS : S.Nonempty) :
    ∃ (r : ℕ) (G : Fin r → Finset (Fin n)),
      0 < r ∧ Blocks x y S (signAt x y (S.min' hS)) G := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    let a := S.min' hS
    let s := signAt x y a
    let U := S.filter (fun i => signAt x y i ≠ s)
    by_cases hU : U.Nonempty
    · let b := U.min' hU
      have hb : b ∈ S ∧ signAt x y b ≠ s := mem_filter.mp (U.min'_mem hU)
      have hab : a < b := lt_of_le_of_ne (S.min'_le _ hb.1)
        (fun h => hb.2 (congrArg (signAt x y) h.symm))
      let T := S.filter (fun i => b ≤ i)
      let L := S.filter (fun i => i < b)
      have hbT : b ∈ T := mem_filter.mpr ⟨hb.1,le_rfl⟩
      have haL : a ∈ L := mem_filter.mpr ⟨S.min'_mem hS,hab⟩
      have hT : T.Nonempty := ⟨b,hbT⟩
      have hbmin : T.min' hT = b :=
        le_antisymm (T.min'_le _ hbT) (mem_filter.mp (T.min'_mem hT)).2
      have hs : signAt x y b = -s := by
        have hn : signAt x y b ≠ signAt x y a := hb.2
        unfold s
        rcases signAt_cases x y a with h|h <;> rcases signAt_cases x y b with g|g <;>
          simp only [g,h,neg_neg,ne_eq,not_true_eq_false] at hn ⊢
      have hsub : T ⊂ S := by
        refine ⟨filter_subset _ _,fun h => ?_⟩
        exact hab.not_ge (mem_filter.mp (h (S.min'_mem hS))).2
      obtain ⟨r,G,_,hg⟩ := ih T hsub hT
      rw [hbmin,hs] at hg
      let G' : Fin (r+1) → Finset (Fin n) := Fin.cons L G
      refine ⟨r+1,G',Nat.succ_pos _,?_⟩
      change Blocks x y S s G'
      constructor
      · intro i
        constructor
        · intro hi
          rcases lt_or_ge i b with h|h
          · exact ⟨0,by simpa only [G', Fin.cons_zero] using
              (show i ∈ L from mem_filter.mpr ⟨hi,h⟩)⟩
          · obtain ⟨j,hj⟩ := (hg.part i).mp (mem_filter.mpr ⟨hi,h⟩)
            exact ⟨j.succ, by simpa only [G',Fin.cons_succ] using hj⟩
        · rintro ⟨j,hj⟩
          cases j using Fin.cases with
          | zero =>
            simp only [G',Fin.cons_zero] at hj
            exact (mem_filter.mp hj).1
          | succ j =>
            simp only [G',Fin.cons_succ] at hj
            exact (mem_filter.mp ((hg.part i).mpr ⟨j,hj⟩)).1
      · intro j
        cases j using Fin.cases with
        | zero => simpa only [G',Fin.cons_zero] using (show L.Nonempty from ⟨a,haL⟩)
        | succ j => simpa only [G',Fin.cons_succ] using hg.live j
      · intro j k hjk i hi l hl
        cases k using Fin.cases with
        | zero => exact False.elim ((Fin.not_lt_zero _) hjk)
        | succ k =>
          simp only [G',Fin.cons_succ] at hl
          cases j using Fin.cases with
          | zero =>
            simp only [G',Fin.cons_zero] at hi
            exact lt_of_lt_of_le (mem_filter.mp hi).2
              (mem_filter.mp ((hg.part l).mpr ⟨k,hl⟩)).2
          | succ j =>
            simp only [G',Fin.cons_succ] at hi
            exact hg.ordered j k (Fin.succ_lt_succ_iff.mp hjk) i hi l hl
      · intro j i hi
        cases j using Fin.cases with
        | zero =>
          simp only [G',Fin.cons_zero] at hi
          obtain ⟨his,hib⟩ := mem_filter.mp hi
          have h : signAt x y i = s :=
            Classical.byContradiction fun hn => hib.not_ge (U.min'_le _ (mem_filter.mpr ⟨his,hn⟩))
          simp [h,alter]
        | succ j =>
          simp only [G',Fin.cons_succ] at hi
          rw [hg.signs j i hi]
          simp [alter,pow_succ]
    · refine ⟨1,fun _ => S,Nat.zero_lt_one,?_⟩
      constructor
      · intro i
        exact ⟨fun h => ⟨0,h⟩,fun ⟨_,h⟩ => h⟩
      · exact fun _ => hS
      · intro j k h
        exact False.elim (h.ne (Subsingleton.elim _ _))
      · intro j i hi
        have h : signAt x y i = s :=
          Classical.byContradiction fun hn => hU ⟨i,mem_filter.mpr ⟨hi,hn⟩⟩
        rw [Subsingleton.elim j 0,h]
        simp [alter,s,a]

def active (x y : Fin n → ℝ) := univ.filter (fun i => x i ≠ y i)

@[simp] lemma mem_active (i : Fin n) : i ∈ active x y ↔ x i ≠ y i := by simp [active]

theorem make_blocks (hxy : x ≠ y) :
    ∃ (r : ℕ) (s : ℝ) (G : Fin r → Finset (Fin n)),
      0 < r ∧ (s = 1 ∨ s = -1) ∧ Blocks x y (active x y) s G := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hxy
  obtain ⟨k,H,hk,hh⟩ := group_signs x y (active x y) ⟨i,(mem_active i).mpr hi⟩
  exact ⟨k,_,H,hk,signAt_cases _ _ _,hh⟩


namespace Blocks

variable (h : Blocks x y (active x y) s G)
include h

lemma diff (j : Fin r) (i : Fin n) (hi : i ∈ G j) : x i ≠ y i :=
  (mem_active _).mp ((h.part i).mpr ⟨j,hi⟩)

lemma find (i : Fin n) (hi : x i ≠ y i) : ∃ j, i ∈ G j :=
  (h.part i).mp ((mem_active i).mpr hi)

lemma unique {i : Fin n} {j k : Fin r} (hj : i ∈ G j) (hk : i ∈ G k) : j = k := by
  rcases lt_trichotomy j k with e|e|e
  · exact False.elim ((lt_irrefl _) (h.ordered _ _ e _ hj _ hk))
  · exact e
  · exact False.elim ((lt_irrefl _) (h.ordered _ _ e _ hk _ hj))

lemma separated (hx : Monotone x) (hy : Monotone y) : Separated x y G := by
  intro j k hjk i hi l hl
  let d : Fin r := ⟨j.val+1, by omega⟩
  have hjd : j < d := by show j.val < j.val+1; omega
  have hdk : d ≤ k := by show j.val+1 ≤ k.val; omega
  obtain ⟨b,hb,hbl⟩ : ∃ b ∈ G d, b ≤ l := by
    rcases hdk.eq_or_lt with he|he
    · exact ⟨l,he.symm ▸ hl,le_rfl⟩
    obtain ⟨b,hb⟩ := h.live d
    exact ⟨b,hb,(h.ordered _ _ he _ hb _ hl).le⟩
  have hib := (h.ordered _ _ hjd _ hi _ hb).le
  have hsign : signAt x y b = -signAt x y i := by
    rw [h.signs _ _ hb,h.signs _ _ hi,alter_next (j:=j) (k:=d) rfl]
  apply le_trans _ (min_le_min (hx hbl) (hy hbl))
  unfold signAt at hsign
  split at hsign <;> split at hsign
  · norm_num at hsign
  · next hb hi => rw [max_eq_left (le_of_not_gt hi), min_eq_left hb.le]; exact hx hib
  · next hb hi => rw [max_eq_right hi.le, min_eq_right (le_of_not_gt hb)]; exact hy hib
  · norm_num at hsign

lemma sum (f : Fin n → ℝ) (hf : ∀ i, x i = y i → f i = 0) :
    (∑ i, f i) = ∑ j, ∑ i ∈ G j, f i := by
  have hd : (↑(univ : Finset (Fin r)) : Set (Fin r)).PairwiseDisjoint G := by
    intro j _ k _ hjk
    exact Finset.disjoint_left.mpr (fun _ hi hi' => hjk (h.unique hi hi'))
  have hset : (univ.biUnion G) = active x y := by
    ext i
    rw [mem_biUnion, h.part]
    simp only [mem_univ,true_and]
  rw [← Finset.sum_biUnion hd,hset]
  unfold active
  symm
  exact Finset.sum_filter_of_ne (fun i _ hn he => hn (hf i he))

lemma signed_sum (f : ℝ → ℝ) (hf : Monotone f) :
    (∑ i, f (y i)) - (∑ i, f (x i)) =
    ∑ j, alter s j * ∑ i ∈ G j, |f (y i) - f (x i)| := by
  rw [← Finset.sum_sub_distrib,h.sum _ (fun i he => by simp [he])]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [← h.signs j i hi]
  unfold signAt
  split
  · next he => rw [abs_of_nonneg (sub_nonneg.mpr (hf he.le)),one_mul]
  · next he => rw [abs_of_nonpos (sub_nonpos.mpr (hf (le_of_not_gt he))),neg_one_mul,neg_neg]

end Blocks
end Brady
end
end

/- 03   KernelDeriv -/

section

/-!
The derivative along a swept interval, including the correct side at a knot.
-/

noncomputable section
open Set Filter Topology
namespace Brady

theorem hinge_deriv {q : ℕ} (hq : 1 ≤ q) (t x y : ℝ) :
    HasDerivWithinAt (hinge q t) (slope q t x y) (Set.Icc (min x y) (max x y)) x := by
  have hp : HasDerivAt (fun z : ℝ => (z - t)^q) ((q:ℝ) * (x - t)^(q-1)) x := by
    simpa only [Pi.pow_apply, id_eq, mul_one] using ((hasDerivAt_id' x).sub_const t).pow q
  have hplus (z : ℝ) (hz : t ≤ z) : hinge q t z = (z - t)^q := by
    rw [hinge, max_eq_left (sub_nonneg.mpr hz)]
  have hminus (z : ℝ) (hz : z ≤ t) : hinge q t z = 0 := by
    rw [hinge, max_eq_right (sub_nonpos.mpr hz), zero_pow (Nat.ne_of_gt hq)]
  have hx : x ∈ Icc (min x y) (max x y) := ⟨min_le_left _ _, le_max_left _ _⟩
  unfold slope
  split
  next h =>
    rcases h with h|⟨rfl,h⟩
    · apply hp.hasDerivWithinAt.congr_of_eventuallyEq_of_mem _ hx
      filter_upwards [(eventually_ge_nhds h).filter_mono nhdsWithin_le_nhds] with z hz
      exact hplus z hz
    · apply hp.hasDerivWithinAt.congr _ (hplus _ le_rfl)
      intro z hz
      exact hplus z ((min_eq_left h.le).symm.le.trans hz.1)
  next h =>
    apply (hasDerivWithinAt_const x _ (0:ℝ)).congr_of_eventuallyEq_of_mem _ hx
    rcases lt_or_eq_of_le (not_lt.mp (fun a => h (Or.inl a))) with hlt|heq
    · filter_upwards [(eventually_le_nhds hlt).filter_mono nhdsWithin_le_nhds] with z hz
      exact hminus z hz
    · have hy : y ≤ x := not_lt.mp (fun hxy => h (.inr ⟨heq.symm,hxy⟩))
      filter_upwards [self_mem_nhdsWithin] with z hz
      exact hminus z (hz.2.trans ((max_eq_left hy).le.trans heq.le))

end Brady
end
end

/- 04   Move -/

section

/-!
# An admissible infinitesimal displacement

Use one speed per sign block. Each output derivative has the weak
sign of its residual, including a zero derivative when already equal.
-/

noncomputable section
namespace Brady
open Finset Set Filter Topology

variable {m n r q : ℕ} {x y : Fin n → ℝ} {s : ℝ} {G : Fin r → Finset (Fin n)}
  {t : Fin m → ℝ}

def lengthTo (y x : Fin n → ℝ) : ℝ := ∑ i, |y i - x i|

lemma continuous_lengthTo (y : Fin n → ℝ) : Continuous (lengthTo y) :=
  continuous_finset_sum _ (fun _ _ => (continuous_const.sub (continuous_apply _)).abs)

lemma monotone_hinge (q : ℕ) (t : ℝ) : Monotone (hinge q t) :=
  fun _ _ h => pow_le_pow_left₀ (le_max_right _ _)
    (max_le_max (sub_le_sub h (le_refl t)) le_rfl) _

lemma continuous_Phi (q : ℕ) (t : ℝ) : Continuous (Phi (n:=n) q t) := by
  apply continuous_finset_sum
  intro i _
  exact (((continuous_apply i).sub continuous_const).max continuous_const).pow _

def HasMove (q : ℕ) : Prop :=
  ∀ {m n r : ℕ} (t : Fin m → ℝ), StrictMono t →
    ∀ (x y : Fin n → ℝ), Monotone x → Monotone y →
      ∀ (s : ℝ) (G : Fin r → Finset (Fin n)), 0 < r → (s = 1 ∨ s = -1) →
        Blocks x y (active x y) s G →
        ∃ w : Fin r → ℝ, (∀ j, 0 ≤ w j) ∧ (∃ j, 0 < w j) ∧
          ∀ i : Fin m,
            (0 ≤ (∑ j, alter s j * secants q t x y G i j) →
              0 ≤ ∑ j, alter s j * w j * tangents q t x y G i j) ∧
            ((∑ j, alter s j * secants q t x y G i j) ≤ 0 →
              (∑ j, alter s j * w j * tangents q t x y G i j) ≤ 0)

def Towards (q : ℕ) (t : Fin m → ℝ) (x y : Fin n → ℝ)
    (z : ℝ → Fin n → ℝ) (c : ℝ) : Prop :=
  0 < c ∧ z 0 = x ∧
  (∀ u ∈ Icc (0 : ℝ) 1,
    Monotone (z u) ∧ (∀ i, z u i ∈ uIcc (x i) (y i)) ∧
    lengthTo y (z u) = lengthTo y x - u*c) ∧
  ∀ i, ∃ d, HasDerivWithinAt (fun u => Phi q (t i) (z u)) d (Icc (0 : ℝ) 1) 0 ∧
    (Phi q (t i) x ≤ Phi q (t i) y → 0 ≤ d) ∧
    (Phi q (t i) y ≤ Phi q (t i) x → d ≤ 0)

def speed (G : Fin r → Finset (Fin n)) (w : Fin r → ℝ) (i : Fin n) : ℝ :=
  ∑ j, if i ∈ G j then w j else 0

lemma Blocks.speed_on (h : Blocks x y (active x y) s G) (w : Fin r → ℝ)
    {i j} (hi : i ∈ G j) : speed G w i = w j := by
  unfold speed
  rw [Finset.sum_eq_single j, if_pos hi]
  · intro k _ hkj
    exact if_neg (fun hk => hkj (h.unique hk hi))
  · simp

lemma speed_bounds {w : Fin r → ℝ} (hw : ∀ j, 0 ≤ w j) (i : Fin n) :
    0 ≤ speed G w i ∧ speed G w i ≤ ∑ j, w j := by
  constructor
  · exact Finset.sum_nonneg (fun j _ => by split <;> simp [hw])
  · exact Finset.sum_le_sum (fun j _ => by split <;> simp [hw])

def move (x y : Fin n → ℝ) (v : Fin n → ℝ) (u : ℝ) (i : Fin n) : ℝ :=
  x i + u * (v i * (y i - x i))

@[simp] lemma move_zero (x y v : Fin n → ℝ) : move x y v 0 = x := by
  ext
  simp [move]

lemma move_Icc {v : Fin n → ℝ} (hv : ∀ i, v i ∈ Icc (0:ℝ) 1)
    {u : ℝ} (hu : u ∈ Icc (0:ℝ) 1) (i : Fin n) :
    move x y v u i ∈ uIcc (x i) (y i) := by
  let a := u * v i
  have ha : 0 ≤ a := mul_nonneg hu.1 (hv i).1
  have hb : a ≤ 1 := (mul_le_of_le_one_right hu.1 (hv i).2).trans hu.2
  unfold move
  rw [← mul_assoc]
  rcases le_total (x i) (y i) with h|h
  · exact mem_uIcc.mpr (.inl ⟨le_add_of_nonneg_right (mul_nonneg ha (sub_nonneg.mpr h)),
      by linarith only [mul_le_of_le_one_left (sub_nonneg.mpr h) hb]⟩)
  · have he := mul_le_of_le_one_left (sub_nonneg.mpr h) hb
    have hn := mul_nonpos_of_nonneg_of_nonpos ha (sub_nonpos.mpr h)
    exact mem_uIcc.mpr (.inr ⟨by linarith only [he], add_le_of_nonpos_right hn⟩)

lemma Blocks.move_sorted (h : Blocks x y (active x y) s G)
    (hx : Monotone x) (hy : Monotone y)
    {v : Fin n → ℝ} (hv : ∀ i, v i ∈ Icc (0:ℝ) 1)
    (hG : ∀ j, ∀ i ∈ G j, ∀ l ∈ G j, v i = v l)
    {u : ℝ} (hu : u ∈ Icc (0:ℝ) 1) : Monotone (move x y v u) := by
  intro i l hil
  have hbox {d : Fin n} : move x y v u d ∈ Icc (min (x d) (y d)) (max (x d) (y d)) :=
    move_Icc hv hu d
  have hsep : max (x i) (y i) ≤ min (x l) (y l) → move x y v u i ≤ move x y v u l :=
    fun h => hbox.2.trans (h.trans hbox.1)
  by_cases hi : x i = y i
  · apply hsep
    exact max_le (le_min (hx hil) (hi.le.trans (hy hil)))
      (le_min (hi.ge.trans (hx hil)) (hy hil))
  by_cases hl : x l = y l
  · apply hsep
    exact max_le (le_min (hx hil) ((hx hil).trans hl.le))
      (le_min ((hy hil).trans hl.ge) (hy hil))
  obtain ⟨j,hj⟩ := h.find _ hi
  obtain ⟨k,hk⟩ := h.find _ hl
  rcases lt_trichotomy j k with hjk|hjk|hjk
  · exact hsep (h.separated hx hy j k hjk i hj l hk)
  · subst k
    have hu' := mul_nonneg hu.1 (hv l).1
    have hu'' := (mul_le_of_le_one_right hu.1 (hv l).2).trans hu.2
    unfold move
    rw [hG j i hj l hk]
    linarith only [mul_le_mul_of_nonneg_left (hx hil) (sub_nonneg.mpr hu''),
                   mul_le_mul_of_nonneg_left (hy hil) hu']
  · exact False.elim ((h.ordered k j hjk l hk i hj).not_ge hil)

lemma length_move {v : Fin n → ℝ} (hv : ∀ i, v i ∈ Icc (0:ℝ) 1)
    {u : ℝ} (hu : u ∈ Icc (0:ℝ) 1) :
    lengthTo y (move x y v u) = lengthTo y x - u * ∑ i, v i * |y i - x i| := by
  unfold lengthTo
  rw [Finset.mul_sum,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have hu' := (mul_le_of_le_one_right hu.1 (hv i).2).trans hu.2
  have he : y i - move x y v u i = (1 - u * v i) * (y i - x i) := by unfold move; ring
  rw [he,abs_mul,abs_of_nonneg (sub_nonneg.mpr hu')]
  ring

lemma move_deriv (hq : 1 ≤ q) (a : ℝ) (x y : Fin n → ℝ) {v : Fin n → ℝ}
    (hv : ∀ i, v i ∈ Icc (0:ℝ) 1) :
    HasDerivWithinAt (fun u => Phi q a (move x y v u))
      (∑ i, slope q a (x i) (y i) * (v i * (y i - x i))) (Icc (0:ℝ) 1) 0 := by
  apply HasDerivWithinAt.fun_sum (A := fun i u => hinge q a (move x y v u i))
  intro i _
  have hh : HasDerivWithinAt (fun u => move x y v u i) (v i * (y i - x i)) (Icc (0:ℝ) 1) 0 := by
    simpa only [one_mul,move] using
      (((hasDerivAt_id' (0:ℝ)).mul_const (v i * (y i - x i))).const_add (x i)).hasDerivWithinAt
        (s:=Icc (0:ℝ) 1)
  have hd : HasDerivWithinAt (hinge q a) (slope q a (x i) (y i))
      (Icc (min (x i) (y i)) (max (x i) (y i))) (move x y v 0 i) := by
    rw [move_zero]
    exact hinge_deriv hq _ _ _
  exact hd.comp (h₂:=hinge q a) (h:=fun u => move x y v u i) 0 hh
    (fun _ hu => move_Icc hv hu i)

lemma move_scale (h : Blocks x y (active x y) s G)
    {w : Fin r → ℝ} (hw : ∀ j, 0 ≤ w j) (hp : ∃ j, 0 < w j) :
    ∃ (v : Fin n → ℝ) (a : ℝ), 0 < a ∧
      (∀ i, v i ∈ Icc (0:ℝ) 1) ∧ (∀ j, ∀ i ∈ G j, v i = a*w j) ∧
      0 < ∑ i, v i * |y i - x i| := by
  let b := 1 + ∑ j, w j
  have hb : 0 < b := add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg (fun j _ => hw j))
  let v (i : Fin n) := b⁻¹ * speed G w i
  have hv : ∀ i, v i ∈ Icc (0:ℝ) 1 := by
    intro i
    obtain ⟨h1,h2⟩ := speed_bounds (G:=G) hw i
    refine ⟨mul_nonneg (inv_pos.mpr hb).le h1,?_⟩
    unfold v
    rw [inv_mul_le_iff₀ hb,mul_one]
    exact h2.trans (le_add_of_nonneg_left zero_le_one)
  refine ⟨v,b⁻¹,inv_pos.mpr hb,hv,fun j i hi => by unfold v; rw [h.speed_on w hi],?_⟩
  refine Finset.sum_pos' (fun i _ => mul_nonneg (hv i).1 (abs_nonneg _)) ?_
  obtain ⟨j,hj⟩ := hp
  obtain ⟨i,hi⟩ := h.live j
  refine ⟨i,Finset.mem_univ _,mul_pos ?_ (abs_pos.mpr (sub_ne_zero.mpr (h.diff j i hi).symm))⟩
  unfold v
  rw [h.speed_on w hi]
  exact mul_pos (inv_pos.mpr hb) hj

lemma towards_of_move (hq : 1 ≤ q) (hm : HasMove q) (ht : StrictMono t)
    (hx : Monotone x) (hy : Monotone y) (hxy : x ≠ y) :
    ∃ (z : ℝ → Fin n → ℝ) (c : ℝ), Towards q t x y z c := by
  obtain ⟨r,s,G,hr,hs,hg⟩ := make_blocks hxy
  obtain ⟨w,hw,hp,hd⟩ := hm t ht x y hx hy s G hr hs hg
  obtain ⟨v,a,ha,hv,he,hc⟩ := move_scale hg hw hp
  refine ⟨move x y v,_,hc,move_zero _ _ _,?_,?_⟩
  · intro u hu
    exact ⟨hg.move_sorted hx hy hv (fun j i hi l hl => (he j i hi).trans (he j l hl).symm) hu,
      fun _ => move_Icc hv hu _, length_move hv hu⟩
  intro i
  have hb : Phi q (t i) y - Phi q (t i) x = ∑ j, alter s j * secants q t x y G i j :=
    hg.signed_sum _ (monotone_hinge _ _)
  have hmove := move_deriv hq (t i) x y hv
  have hdv :
      (∑ l, slope q (t i) (x l) (y l) * (v l * (y l - x l))) =
      a * ∑ j, alter s j * w j * tangents q t x y G i j := by
    rw [hg.sum _ (fun l e => by simp [e]),Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [tangents,Matrix.of_apply,Finset.mul_sum,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro l hl
    conv_lhs => rw [he _ _ hl,signAt_eq x y l,hg.signs _ _ hl]
    ring
  rw [hdv] at hmove
  refine ⟨_,hmove,fun h => mul_nonneg ha.le ((hd i).1 ?_),
    fun h => mul_nonpos_of_nonneg_of_nonpos ha.le ((hd i).2 ?_)⟩
  · rw [← hb]
    exact sub_nonneg.mpr h
  · rw [← hb]
    exact sub_nonpos.mpr h

end Brady

#print axioms Brady.towards_of_move
end
end

/- 05   KernelScalar -/

section

/-!
A scalar criterion for replacing a tangent by a secant. We test against a linear
functional, eventually the determinant with all other columns fixed. Right
derivatives suffice even at a knot of the first truncated power.
-/

noncomputable section
open Set
namespace Brady.Kernel

abbrev Vec (p : ℕ) := Fin p → ℝ
variable {p q : ℕ}

def profile (q : ℕ) (t : Vec p) (z : ℝ) : Vec p := fun i => hinge q (t i) z

def ray (q : ℕ) (t : Vec p) (z w : ℝ) : Vec p := fun i => slope q (t i) z w

def sweep (q : ℕ) (t : Vec p) (a b : ℝ) (v : Vec p) : Prop :=
  ∃ z ∈ Icc a b, ∃ w ∈ Icc a b, z ≠ w ∧ v = ray q t z w

def chord (q : ℕ) (t : Vec p) (x y : ℝ) : Vec p :=
  profile q t (max x y) - profile q t (min x y)

def initial (q : ℕ) (t : Vec p) (x y : ℝ) : Vec p :=
  |y - x| • ray q t x y

lemma continuous_profile (q : ℕ) (t : Vec p) : Continuous (profile q t) := by
  apply continuous_pi
  intro i
  exact ((continuous_id.sub (continuous_const (y := t i))).max continuous_const).pow q

lemma functional_deriv (hq : 1 ≤ q) (t : Vec p) (L : Vec p →ₗ[ℝ] ℝ) (z w : ℝ) :
    HasDerivWithinAt (fun u => L (profile q t u)) (L (ray q t z w))
      (Icc (min z w) (max z w)) z := by
  have hd : HasDerivWithinAt (profile q t) (ray q t z w) (Icc (min z w) (max z w)) z :=
    hasDerivWithinAt_pi.mpr fun i => hinge_deriv hq (t i) z w
  exact (LinearMap.toContinuousLinearMap L).hasFDerivAt.comp_hasDerivWithinAt z hd

lemma functional_mono (hq : 1 ≤ q) (t : Vec p) {a b : ℝ} (L : Vec p →ₗ[ℝ] ℝ)
    (hn : ∀ v, sweep q t a b v → 0 ≤ L v) :
    MonotoneOn (fun u => L (profile q t u)) (Icc a b) := by
  let f := fun u => L (profile q t u)
  have hc : Continuous f := (LinearMap.toContinuousLinearMap L).continuous.comp
    (continuous_profile q t)
  intro z hz w hw hzw
  have hd (u : ℝ) (hu : u ∈ Ico z w) :
      HasDerivWithinAt f (L (ray q t u w)) (Ici u) u := by
    have h := functional_deriv hq t L u w
    rw [min_eq_left hu.2.le, max_eq_right hu.2.le, HasDerivWithinAt,
      nhdsWithin_Icc_eq_nhdsGE hu.2] at h
    exact h
  have hbound (u : ℝ) (hu : u ∈ Ico z w) : 0 ≤ L (ray q t u w) :=
    hn _ ⟨u,⟨hz.1.trans hu.1,hu.2.le.trans hw.2⟩,w,hw,hu.2.ne,rfl⟩
  exact image_le_of_deriv_right_le_deriv_boundary
    (f := fun _ => f z) (f' := fun _ => 0) (B := f) (B' := fun u => L (ray q t u w))
    (a := z) (b := w) continuousOn_const (fun u _ => hasDerivWithinAt_const u _ _)
    le_rfl hc.continuousOn hd hbound (right_mem_Icc.mpr hzw)

lemma chord_nonneg (hq : 1 ≤ q) (t : Vec p) (x y : ℝ) (L : Vec p →ₗ[ℝ] ℝ)
    (hn : ∀ v, sweep q t (min x y) (max x y) v → 0 ≤ L v) :
    0 ≤ L (chord q t x y) := by
  have h : min x y ≤ max x y := (min_le_left _ _).trans (le_max_left _ _)
  rw [chord, map_sub, sub_nonneg]
  exact functional_mono hq t L hn (left_mem_Icc.mpr h) (right_mem_Icc.mpr h) h

lemma initial_nonneg (t : Vec p) (q : ℕ) (x y : ℝ) (hne : x ≠ y)
    (L : Vec p →ₗ[ℝ] ℝ) (hn : ∀ v, sweep q t (min x y) (max x y) v → 0 ≤ L v) :
    0 ≤ L (initial q t x y) := by
  rw [initial, map_smul, smul_eq_mul]
  exact mul_nonneg (abs_nonneg _) (hn _ ⟨x, ⟨min_le_left _ _,le_max_left _ _⟩, y,
    ⟨min_le_right _ _,le_max_right _ _⟩, hne, rfl⟩)

lemma chord_pos (hq : 1 ≤ q) (t : Vec p) (x y : ℝ) (hne : x ≠ y) (L : Vec p →ₗ[ℝ] ℝ)
    (hn : ∀ v, sweep q t (min x y) (max x y) v → 0 ≤ L v)
    (hp : 0 < L (initial q t x y)) : 0 < L (chord q t x y) := by
  have h := functional_mono hq t L hn
  have hab : min x y < max x y := min_lt_max.mpr hne
  have hx : x ∈ Icc (min x y) (max x y) := ⟨min_le_left _ _, le_max_left _ _⟩
  rw [chord, map_sub, sub_pos]
  by_contra! hle
  let f := fun u => L (profile q t u)
  have heq (u : ℝ) (hu : u ∈ Icc (min x y) (max x y)) : f u = f (min x y) :=
    le_antisymm ((h hu (right_mem_Icc.mpr hab.le) hu.2).trans hle)
      (h (left_mem_Icc.mpr hab.le) hu hu.1)
  have hzero : HasDerivWithinAt f 0 (Icc (min x y) (max x y)) x :=
    (hasDerivWithinAt_const x _ (f (min x y))).congr heq (heq x hx)
  have hu := uniqueDiffOn_Icc hab x hx
  have he : L (ray q t x y) = 0 := ((functional_deriv hq t L x y).derivWithin hu).symm.trans
    (hzero.derivWithin hu)
  rw [initial, map_smul, he, smul_zero] at hp
  exact lt_irrefl _ hp

end Brady.Kernel
end
end

/- 06   KernelDet -/

section

/-!
Nonnegative determinant tests are stable under passage to the positive hull
in each column. We store the columns as rows, using invariance under transpose.
-/

noncomputable section
namespace Brady.Kernel

variable {p : ℕ}

def Hull (P : Vec p → Prop) (v : Vec p) : Prop :=
  ∀ L : Vec p →ₗ[ℝ] ℝ, (∀ w, P w → 0 ≤ L w) → 0 ≤ L v

lemma Hull.of_mem {P : Vec p → Prop} {v : Vec p} (hv : P v) : Hull P v :=
  fun _ h => h v hv

def Test (P : Fin p → Vec p → Prop) : Prop :=
  ∀ V : Fin p → Vec p, (∀ j, P j (V j)) → 0 ≤ (Matrix.of V).det

def slot (V : Fin p → Vec p) (j : Fin p) : Vec p →ₗ[ℝ] ℝ where
  toFun v := (Matrix.of (Function.update V j v)).det
  map_add' v w := Matrix.det_updateRow_add (Matrix.of V) j v w
  map_smul' c v := Matrix.det_updateRow_smul (Matrix.of V) j c v

lemma slot_self (V : Fin p → Vec p) (j : Fin p) : slot V j (V j) = (Matrix.of V).det := by
  change (Matrix.of (Function.update V j (V j))).det = _
  rw [Function.update_eq_self]

lemma Test.hull {P : Fin p → Vec p → Prop} (h : Test P) : Test (fun j => Hull (P j)) := by
  have aux (S : Finset (Fin p)) (V : Fin p → Vec p)
      (hv : ∀ i, Hull (P i) (V i)) (hp : ∀ i, i ∉ S → P i (V i)) :
      0 ≤ (Matrix.of V).det := by
    induction S using Finset.induction_on generalizing V with
    | empty => exact h V (fun i => hp i (Finset.notMem_empty _))
    | @insert j S _ ih =>
      rw [← slot_self V j]
      apply hv j
      intro w hw
      apply ih (Function.update V j w)
      · intro i
        by_cases hi : i = j
        · subst i
          rw [Function.update_self]
          exact Hull.of_mem hw
        rw [Function.update_of_ne hi]
        exact hv i
      · intro i hi
        by_cases hij : i = j
        · subst i
          rw [Function.update_self]
          exact hw
        rw [Function.update_of_ne hij]
        exact hp i (by simp only [Finset.mem_insert, hij, hi, or_self, not_false_eq_true])
  exact fun V hv => aux Finset.univ V hv (by simp)

lemma Test.transfer {P : Fin p → Vec p → Prop} (h : Test P)
    {A B : Fin p → Vec p} (ha : ∀ j, Hull (P j) (A j)) (hb : ∀ j, Hull (P j) (B j))
    (ht : ∀ j (L : Vec p →ₗ[ℝ] ℝ), (∀ v, P j v → 0 ≤ L v) → 0 < L (A j) → 0 < L (B j))
    (hpos : 0 < (Matrix.of A).det) : 0 < (Matrix.of B).det := by
  let mix := fun (S : Finset (Fin p)) (i : Fin p) => if i ∈ S then B i else A i
  have hm (S : Finset (Fin p)) (i : Fin p) : Hull (P i) (mix S i) := by
    unfold mix
    split
    · exact hb i
    exact ha i
  have aux (S : Finset (Fin p)) : 0 < (Matrix.of (mix S)).det := by
    induction S using Finset.induction_on with
    | empty => simpa [mix] using hpos
    | @insert j S hj ih =>
      have hn (w : Vec p) (hw : P j w) : 0 ≤ slot (mix S) j w := by
        apply h.hull (Function.update (mix S) j w)
        intro i
        by_cases hi : i = j
        · subst i
          rw [Function.update_self]
          exact Hull.of_mem hw
        rw [Function.update_of_ne hi]
        exact hm S i
      have hs : slot (mix S) j (A j) = (Matrix.of (mix S)).det := by
        exact (congrArg (slot (mix S) j) (show A j = mix S j by simp [mix,hj])).trans
          (slot_self _ _)
      have he : mix (insert j S) = Function.update (mix S) j (B j) := by
        funext i
        by_cases hij : i = j
        · subst i
          simp [mix]
        simp [mix, hij]
      rw [he]
      exact ht j _ hn (hs.symm ▸ ih)
  simpa [mix] using aux Finset.univ

end Brady.Kernel
end
end

/- 07   KernelPoints -/

section

/-!
The truncated-power slope kernel is totally nonnegative on separated sweeps.
For degree one the matrices are step matrices. In the induction step,
successive differences of point values are chords of the preceding degree.
-/

noncomputable section
open Set
namespace Brady.Kernel

variable {p q : ℕ}

def Ordered (z w : Vec p) : Prop :=
  ∀ i j, i < j → max (z i) (w i) ≤ min (z j) (w j)

def PointTN (q : ℕ) : Prop :=
  ∀ {p : ℕ} (t : Vec p), StrictMono t → ∀ z w : Vec p, Ordered z w →
    0 ≤ (Matrix.of fun j => ray q t (z j) (w j)).det

lemma step_nonneg : PointTN 1 := by
  intro p
  induction p with
  | zero =>
    intro t _ z w _
    simp
  | succ p ih =>
    intro t ht z w ho
    let M := Matrix.of fun j => ray 1 t (z j) (w j)
    change 0 ≤ M.det
    by_cases h : ∃ i : Fin (p+1), i ≠ 0 ∧ (t i < z 0 ∨ (t i = z 0 ∧ z 0 < w 0))
    · obtain ⟨i,hi,ha⟩ := h
      have hti : t 0 < t i := ht (lt_of_le_of_ne (Fin.zero_le _) hi.symm)
      have htmax : t i < max (z 0) (w 0) := by
        rcases ha with hlt|⟨he,hlt⟩
        · exact hlt.trans_le (le_max_left _ _)
        exact he.trans_lt (hlt.trans_le (le_max_right _ _))
      have heq (k : Fin (p+1)) : M k i = M k 0 := by
        have hki : t i < z k ∨ (t i = z k ∧ z k < w k) := by
          by_cases hk : k = 0
          · subst k
            exact ha
          exact Or.inl (htmax.trans_le ((ho 0 k (lt_of_le_of_ne (Fin.zero_le _) (Ne.symm hk))).trans
            (min_le_left _ _)))
        have hkt : t 0 < z k := hti.trans_le (hki.elim LT.lt.le (fun h => h.1.le))
        simp only [M, Matrix.of_apply, ray, slope, if_pos hki, if_pos (Or.inl hkt),
          Nat.sub_self, pow_zero]
      exact le_of_eq (Matrix.det_zero_of_column_eq (M := M) hi heq).symm
    · have hM (i : Fin (p+1)) (hi : i ≠ 0) : M 0 i = 0 := by
        exact if_neg (fun a => h ⟨i,hi,a⟩)
      rw [Matrix.det_succ_row_zero, Finset.sum_eq_single_of_mem 0 (Finset.mem_univ _)]
      · simp only [Fin.val_zero, pow_zero, one_mul, Fin.succAbove_zero]
        apply mul_nonneg
        · change 0 ≤ slope 1 (t 0) (z 0) (w 0)
          unfold slope
          split <;> simp
        exact ih (fun i => t i.succ) (fun _ _ hij => ht (Fin.succ_lt_succ_iff.mpr hij))
          (fun i => z i.succ) (fun i => w i.succ)
          (fun i j hij => ho i.succ j.succ (Fin.succ_lt_succ_iff.mpr hij))
      · intro i _ hi
        rw [hM i hi, mul_zero, zero_mul]


/-- Allowed arguments for a column need not fill an interval. -/
def probes (q : ℕ) (t : Vec p) (U : Set ℝ) (v : Vec p) : Prop :=
  ∃ z ∈ U, ∃ w ∈ U, z ≠ w ∧ v = ray q t z w

lemma PointTN.ranges (h : PointTN q) (t : Vec p) (ht : StrictMono t)
    (U : Fin p → Set ℝ) (ho : ∀ i j, i < j → ∀ z ∈ U i, ∀ w ∈ U j, z ≤ w) :
    Test (fun j => probes q t (U j)) := by
  intro V hv
  have hex (i : Fin p) : ∃ z w, z ∈ U i ∧ w ∈ U i ∧ V i = ray q t z w := by
    obtain ⟨z,hz,w,hw,_,he⟩ := hv i
    exact ⟨z,w,hz,hw,he⟩
  choose z w hw using hex
  rw [show V = fun i => ray q t (z i) (w i) from funext fun i => (hw i).2.2]
  apply h t ht
  intro i j hij
  apply max_le
  · exact le_min (ho i j hij _ (hw i).1 _ (hw j).1)
      (ho i j hij _ (hw i).1 _ (hw j).2.1)
  exact le_min (ho i j hij _ (hw i).2.1 _ (hw j).1)
    (ho i j hij _ (hw i).2.1 _ (hw j).2.1)

lemma PointTN.chords (h : PointTN q) (hq : 1 ≤ q) (t : Vec p) (ht : StrictMono t)
    (a b : Vec p) (hle : ∀ i, a i ≤ b i) (ho : ∀ i j, i < j → b i ≤ a j) :
    0 ≤ (Matrix.of fun j => chord q t (a j) (b j)).det := by
  have hs : Test (fun j => sweep q t (a j) (b j)) :=
    h.ranges t ht (fun j => Icc (a j) (b j)) fun i j hij _ hz _ hw =>
      hz.2.trans ((ho i j hij).trans hw.1)
  apply hs.hull
  intro j L hL
  apply chord_nonneg hq
  rw [min_eq_left (hle j), max_eq_right (hle j)]
  exact hL

lemma PointTN.values (h : PointTN q) (hq : 1 ≤ q) (t : Vec p) (ht : StrictMono t)
    (z : Vec p) (hz : Monotone z) : 0 ≤ (Matrix.of fun j => profile q t (z j)).det := by
  cases p with
  | zero => simp
  | succ p =>
    let a : Vec (p+1) := Fin.cons (min (t 0) (z 0)) (fun i : Fin p => z i.castSucc)
    have ha (i : Fin (p+1)) : a i ≤ z i := by
      cases i using Fin.cases with
      | zero => exact min_le_right _ _
      | succ i => exact hz (Fin.castSucc_lt_succ_iff.mpr le_rfl).le
    have ho (i j : Fin (p+1)) (hij : i < j) : z i ≤ a j := by
      cases j using Fin.cases with
      | zero => exact False.elim ((not_lt_of_ge (Fin.zero_le i)) hij)
      | succ j =>
        have hij' : i ≤ j.castSucc := Nat.le_of_lt_succ hij
        exact hz hij'
    have hc := h.chords hq t ht a z ha ho
    have he : (Matrix.of fun j => profile q t (z j)).det =
        (Matrix.of fun j => chord q t (a j) (z j)).det := by
      apply Matrix.det_eq_of_forall_row_eq_smul_add_pred (fun _ => 1)
      · intro i
        have ht0 : a 0 ≤ t i := (min_le_left _ _).trans (ht.monotone (Fin.zero_le _))
        have hv : profile q t (a 0) i = 0 := by
          rw [profile, hinge, max_eq_right (sub_nonpos.mpr ht0), zero_pow (Nat.ne_of_gt hq)]
        simp only [Matrix.of_apply, chord, max_eq_right (ha 0), min_eq_left (ha 0),
          Pi.sub_apply, hv, sub_zero]
      · intro i j
        have hi : a i.succ = z i.castSucc := by simp [a]
        have hil : z i.castSucc ≤ z i.succ := hi ▸ ha i.succ
        simp only [Matrix.of_apply, chord, max_eq_right hil, min_eq_left hil,
          Pi.sub_apply, hi, one_mul, sub_add_cancel]
    exact he.symm ▸ hc

lemma slope_succ (hq : 1 ≤ q) (t z w : ℝ) :
    slope (q+1) t z w = ((q+1:ℕ):ℝ) * hinge q t z := by
  unfold slope hinge
  rw [Nat.add_sub_cancel]
  rcases lt_trichotomy t z with h|h|h
  · rw [if_pos (Or.inl h), max_eq_left (sub_nonneg.mpr h.le)]
  · subst z
    simp [zero_pow (Nat.ne_of_gt hq)]
  rw [if_neg (not_or.mpr ⟨not_lt_of_ge h.le, fun he => h.ne he.1.symm⟩),
    max_eq_right (sub_nonpos.mpr h.le), zero_pow (Nat.ne_of_gt hq), mul_zero]

lemma PointTN.succ (h : PointTN q) (hq : 1 ≤ q) : PointTN (q+1) := by
  intro p t ht z w ho
  have hz : Monotone z := by
    intro i j hij
    rcases hij.eq_or_lt with h|h
    · rw [h]
    exact (le_max_left _ _).trans ((ho i j h).trans (min_le_left _ _))
  have he : (Matrix.of fun j => ray (q+1) t (z j) (w j)) =
      ((q+1:ℕ):ℝ) • (Matrix.of fun j => profile q t (z j)) := by
    ext i j
    exact slope_succ hq (t j) (z i) (w i)
  rw [he, Matrix.det_smul]
  exact mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) (h.values hq t ht z hz)

lemma point_tn (hq : 1 ≤ q) : PointTN q := by
  induction q, hq using Nat.le_induction with
  | base => exact step_nonneg
  | succ _ hq ih => exact ih.succ hq

end Brady.Kernel
end
end

/- 08   Kernel -/

section

/-!
# Total nonnegativity and transfer for grouped truncated powers

An arbitrary minor is first restricted to its selected knots and groups.
On each group the tangent and secant are sums of vectors from separated
sweeps. The comparison of these sums is tested by a linear functional in
one slot of the determinant at a time.
-/

noncomputable section
namespace Brady
namespace Kernel

variable {n p q : ℕ}

def window (x y : Vec n) (S : Finset (Fin n)) : Set ℝ :=
  {z | ∃ l ∈ S, z ∈ Set.Icc (min (x l) (y l)) (max (x l) (y l))}

lemma in_window {x y : Vec n} {S : Finset (Fin n)} {l : Fin n}
    {t : Vec p} {v : Vec p} (hl : l ∈ S)
    (hv : sweep q t (min (x l) (y l)) (max (x l) (y l)) v) :
    probes q t (window x y S) v := by
  obtain ⟨z,hz,w,hw,hne,he⟩ := hv
  exact ⟨z,⟨l,hl,hz⟩,w,⟨l,hl,hw⟩,hne,he⟩

lemma hinge_mono (q : ℕ) (t : ℝ) : Monotone (hinge q t) :=
  fun _ _ h => pow_le_pow_left₀ (le_max_right _ _)
    (max_le_max (sub_le_sub_right h t) le_rfl) q

lemma chord_apply (q : ℕ) (t : Vec p) (x y : ℝ) (i : Fin p) :
    chord q t x y i = |hinge q (t i) y - hinge q (t i) x| := by
  change hinge q (t i) (max x y) - hinge q (t i) (min x y) = _
  rcases le_total x y with h|h
  · rw [max_eq_right h, min_eq_left h, abs_of_nonneg (sub_nonneg.mpr (hinge_mono q _ h))]
  rw [max_eq_left h, min_eq_right h, abs_sub_comm,
    abs_of_nonneg (sub_nonneg.mpr (hinge_mono q _ h))]

lemma square (hq : 1 ≤ q) (t : Vec p) (ht : StrictMono t) (x y : Vec n)
    (G : Fin p → Finset (Fin n)) (hg : Separated x y G)
    (hne : ∀ j, ∀ l ∈ G j, x l ≠ y l) :
    0 ≤ (tangents q t x y G).det ∧ 0 ≤ (secants q t x y G).det ∧
    (0 < (tangents q t x y G).det → 0 < (secants q t x y G).det) := by
  let A := fun j => ∑ l ∈ G j, initial q t (x l) (y l)
  let B := fun j => ∑ l ∈ G j, chord q t (x l) (y l)
  have hA : (tangents q t x y G).transpose = Matrix.of A := by
    ext j i
    simp only [Matrix.transpose_apply, tangents, Matrix.of_apply, A, Finset.sum_apply,
      initial, ray, Pi.smul_apply, smul_eq_mul]
  have hB : (secants q t x y G).transpose = Matrix.of B := by
    ext j i
    simp only [Matrix.transpose_apply, secants, Matrix.of_apply, B, Finset.sum_apply,
      chord_apply]
  rw [← Matrix.det_transpose (tangents q t x y G), ← Matrix.det_transpose (secants q t x y G),
    hA, hB]
  let P := fun j => probes q t (window x y (G j))
  have hd : Test P := by
    apply PointTN.ranges (point_tn hq) t ht (fun j => window x y (G j))
    rintro i j hij z ⟨l,hl,hz⟩ w ⟨d,hd,hw⟩
    exact hz.2.trans ((hg i j hij l hl d hd).trans hw.1)
  have hboth (j : Fin p) (L : Vec p →ₗ[ℝ] ℝ) (hn : ∀ v, P j v → 0 ≤ L v) :
      0 ≤ L (A j) ∧ 0 ≤ L (B j) ∧ (0 < L (A j) → 0 < L (B j)) := by
    have hl (l : Fin n) (h : l ∈ G j) (v : Vec p)
        (hv : sweep q t (min (x l) (y l)) (max (x l) (y l)) v) : 0 ≤ L v :=
      hn _ (in_window h hv)
    have ha (l : Fin n) (h : l ∈ G j) : 0 ≤ L (initial q t (x l) (y l)) :=
      initial_nonneg t q _ _ (hne j l h) L (hl l h)
    have hb (l : Fin n) (h : l ∈ G j) : 0 ≤ L (chord q t (x l) (y l)) :=
      chord_nonneg hq t _ _ L (hl l h)
    simp only [A, B, map_sum]
    refine ⟨Finset.sum_nonneg ha, Finset.sum_nonneg hb, ?_⟩
    intro hp
    obtain ⟨l,h,hpos⟩ := (Finset.sum_pos_iff_of_nonneg ha).mp hp
    exact Finset.sum_pos' hb ⟨l,h,chord_pos hq t _ _ (hne j l h) L (hl l h) hpos⟩
  have ha (j : Fin p) : Hull (P j) (A j) := fun L hn => (hboth j L hn).1
  have hb (j : Fin p) : Hull (P j) (B j) := fun L hn => (hboth j L hn).2.1
  exact ⟨hd.hull A ha, hd.hull B hb, hd.transfer ha hb (fun j L hn => (hboth j L hn).2.2)⟩

end Kernel

/-- Every ordered tangent and secant minor is nonnegative, and a strictly
positive tangent minor has a strictly positive secant minor in the same positions. -/
theorem kernel_tn {m n r : ℕ} {q : ℕ} (hq : 1 ≤ q) (t : Fin m → ℝ) (ht : StrictMono t)
    (x y : Fin n → ℝ) (G : Fin r → Finset (Fin n)) (hg : Separated x y G)
    (hne : ∀ j, ∀ l ∈ G j, x l ≠ y l) :
    TN (tangents q t x y G) ∧ TN (secants q t x y G) ∧
    Supports (tangents q t x y G) (secants q t x y G) := by
  have hm (p : ℕ) (u : Fin p → Fin m) (v : Fin p → Fin r) (hu : StrictMono u)
      (hv : StrictMono v) :
      0 ≤ ((tangents q t x y G).submatrix u v).det ∧
      0 ≤ ((secants q t x y G).submatrix u v).det ∧
      (0 < ((tangents q t x y G).submatrix u v).det →
       0 < ((secants q t x y G).submatrix u v).det) :=
    Kernel.square hq (t ∘ u) (ht.comp hu) x y (G ∘ v)
      (fun i j hij => hg (v i) (v j) (hv hij)) (fun j => hne (v j))
  exact ⟨fun p u v hu hv => (hm p u v hu hv).1,
    fun p u v hu hv => (hm p u v hu hv).2.1, fun p u v hu hv => (hm p u v hu hv).2.2⟩

end Brady
end
end

/- 09   Matrix -/

section

/-!
# A sign-matching direction for two totally nonnegative matrices

Choose the largest p < r for which p ordered rows have the opposite weak
alternation and a positive minor in the first p + 1 columns. Break ties by
minimizing the sum of the row indices. Expansion in an inserted row gives
a single direction that works for every row.
-/

noncomputable section
namespace Brady
namespace MatrixMove
open Matrix Finset

variable {m r p : ℕ}

def front (hp : p < r) : Fin (p+1) → Fin r := Fin.castLE hp

lemma front_mono (hp : p < r) : StrictMono (front hp) :=
  Fin.strictMono_castLE hp

def value (B : Matrix (Fin m) (Fin r) ℝ) (s : ℝ) (i : Fin m) : ℝ :=
  ∑ j, alter s j * B i j

def minor (A : Matrix (Fin m) (Fin r) ℝ) (hp : p < r)
    (u : Fin p → Fin m) (j : Fin (p+1)) : ℝ :=
  (A.submatrix u (front hp ∘ j.succAbove)).det

def Marked (A B : Matrix (Fin m) (Fin r) ℝ) (s : ℝ) (hp : p < r)
    (u : Fin p → Fin m) : Prop :=
  StrictMono u ∧ (∀ j, alter s j * value B s (u j) ≤ 0) ∧
  ∃ j, 0 < minor A hp u j

lemma select_rows (hr : 0 < r) (A B : Matrix (Fin m) (Fin r) ℝ) (s : ℝ) :
    ∃ (p : ℕ) (hp : p < r) (u : Fin p → Fin m),
      Marked A B s hp u ∧
      (∀ (q : ℕ) (hq : q < r) (v : Fin q → Fin m), Marked A B s hq v → q ≤ p) ∧
      ∀ v : Fin p → Fin m, Marked A B s hp v →
        (∑ j, (u j).val) ≤ ∑ j, (v j).val := by
  classical
  let P (q : ℕ) := ∃ (hq : q < r) (v : Fin q → Fin m), Marked A B s hq v
  have h0 : P 0 := by
    refine ⟨hr, Fin.elim0, ?_, ?_, 0, ?_⟩
    · intro i
      exact Fin.elim0 i
    · intro i
      exact Fin.elim0 i
    · unfold minor
      rw [Matrix.det_fin_zero]
      exact zero_lt_one
  let p := Nat.findGreatest P r
  obtain ⟨hp,w,hw⟩ := Nat.findGreatest_spec (P := P) (Nat.zero_le r) h0
  let S := univ.filter (fun v : Fin p → Fin m => Marked A B s hp v)
  have hS : S.Nonempty := ⟨w, mem_filter.mpr ⟨mem_univ _, hw⟩⟩
  obtain ⟨u,hu,hmin⟩ := S.exists_min_image (fun v => ∑ j, (v j).val) hS
  refine ⟨p,hp,u,(mem_filter.mp hu).2,?_,?_⟩
  · intro q hq v hv
    exact Nat.le_findGreatest (P := P) hq.le ⟨hq,v,hv⟩
  · intro v hv
    exact hmin v (mem_filter.mpr ⟨mem_univ _,hv⟩)

/-- A square block with positive determinant cannot send the alternating
vector to a vector with the opposite weak alternation. -/
lemma full_block (B : Matrix (Fin m) (Fin (p+1)) ℝ) (hB : TN B)
    (s : ℝ) (hs : s = 1 ∨ s = -1)
    (u : Fin (p+1) → Fin m) (hu : StrictMono u)
    (hd : 0 < (B.submatrix u id).det)
    (hb : ∀ i, alter s i * value B s (u i) ≤ 0) : False := by
  let C := B.submatrix u id
  let D := C.updateCol 0 (fun k => ∑ i, alter s i • C k i)
  have he : D.det = s * C.det := by
    unfold D
    rw [Matrix.det_updateCol_sum]
    simp [alter]
  have hn : s * D.det ≤ 0 := by
    rw [Matrix.det_succ_column_zero, Finset.mul_sum]
    refine Finset.sum_nonpos fun i _ => ?_
    have hc : D.submatrix i.succAbove Fin.succ =
        B.submatrix (u ∘ i.succAbove) Fin.succ := by
      ext a b
      simp [D,C]
    have hi : D i 0 = value B s (u i) := by
      simp [D,C,value]
    rw [hi, hc, ← mul_assoc, ← mul_assoc]
    exact mul_nonpos_of_nonpos_of_nonneg (hb i)
      (hB p _ _ (hu.comp (Fin.strictMono_succAbove i)) Fin.strictMono_succ)
  rw [he, ← mul_assoc, ← sq, sq_eq_one_iff.mpr hs, one_mul] at hn
  exact hd.not_ge hn

/-- If a row is removed from a nonsingular ordered block, one of the
remaining maximal minors is positive. -/
lemma delete_row (A : Matrix (Fin m) (Fin r) ℝ) (hA : TN A) (hp : p < r)
    (e : Fin (p+1) → Fin m) (he : StrictMono e)
    (hd : 0 < (A.submatrix e (front hp)).det) (i : Fin (p+1)) :
    ∃ j, 0 < minor A hp (e ∘ i.succAbove) j := by
  by_contra! hn
  apply hd.ne'
  rw [Matrix.det_succ_row _ i]
  refine Finset.sum_eq_zero fun j _ => ?_
  have h0 : minor A hp (e ∘ i.succAbove) j = 0 := le_antisymm (hn j)
    (hA p _ _ (he.comp (Fin.strictMono_succAbove i))
      ((front_mono hp).comp (Fin.strictMono_succAbove j)))
  unfold minor at h0
  rw [Matrix.submatrix_submatrix, h0, mul_zero]

/-- Insert a row in order, allowing equality for the moment. -/
lemma insert_mono (u : Fin p → Fin m) (hu : StrictMono u) (i : Fin m) :
    ∃ k : Fin (p+1), Monotone (Fin.insertNth (α := fun _ => Fin m) k i u) := by
  let S : Finset (Fin (p+1)) :=
    univ.filter (fun k => ∀ j : Fin p, j.castSucc = k → i ≤ u j)
  have hS : S.Nonempty := by
    refine ⟨Fin.last p,mem_filter.mpr ⟨mem_univ _,?_⟩⟩
    intro j hj
    exact False.elim ((Fin.castSucc_lt_last j).ne hj)
  let k := S.min' hS
  have hk : ∀ j : Fin p, j.castSucc = k → i ≤ u j :=
    (mem_filter.mp (S.min'_mem hS)).2
  have hlo (j : Fin p) (hj : j.castSucc < k) : u j ≤ i := by
    by_contra! h
    apply hj.not_ge
    refine S.min'_le _ (mem_filter.mpr ⟨mem_univ _,?_⟩)
    intro l hl
    have hlj : l = j := (Fin.strictMono_castSucc.injective hl)
    exact h.le.trans_eq (congrArg u hlj.symm)
  have hhi (j : Fin p) (hj : k ≤ j.castSucc) : i ≤ u j := by
    let l : Fin p := ⟨k.val,lt_of_le_of_lt (show k.val ≤ j.val from hj) j.isLt⟩
    exact (hk l (Fin.ext rfl)).trans (hu.monotone (show l ≤ j from hj))
  refine ⟨k,?_⟩
  intro a b hab
  rcases k.eq_self_or_eq_succAbove a with ha | ⟨j,ha⟩
  · subst a
    rcases k.eq_self_or_eq_succAbove b with hb | ⟨l,hb⟩
    · subst b
      exact le_rfl
    · subst b
      rw [Fin.insertNth_apply_same,Fin.insertNth_apply_succAbove]
      exact hhi l (le_of_not_gt fun h =>
        hab.not_gt ((Fin.succAbove_lt_iff_castSucc_lt k l).mpr h))
  · subst a
    rcases k.eq_self_or_eq_succAbove b with hb | ⟨l,hb⟩
    · subst b
      rw [Fin.insertNth_apply_same,Fin.insertNth_apply_succAbove]
      exact hlo j ((Fin.succAbove_lt_iff_castSucc_lt k j).mp
        (lt_of_le_of_ne hab (Fin.succAbove_ne _ _)))
    · subst b
      rw [Fin.insertNth_apply_succAbove,Fin.insertNth_apply_succAbove]
      exact hu.monotone ((Fin.strictMono_succAbove k).le_iff_le.mp hab)

lemma strict_of_nonzero (A : Matrix (Fin m) (Fin r) ℝ)
    {u : Fin p → Fin m} {v : Fin p → Fin r}
    (hu : Monotone u) (hd : (A.submatrix u v).det ≠ 0) : StrictMono u := by
  intro i j hij
  refine lt_of_le_of_ne (hu hij.le) fun he => hd ?_
  exact Matrix.det_zero_of_row_eq hij.ne (by ext a; simp only [Matrix.submatrix_apply,he])

/-- Removing the immediate successor of an inserted row replaces exactly
one entry of the old row tuple. -/
lemma insert_delete (u : Fin p → Fin m) (i : Fin m) (j : Fin p) :
    (Fin.insertNth (α := fun _ => Fin m) j.castSucc i u) ∘ j.succ.succAbove =
      Function.update u j i := by
  funext l
  rcases lt_trichotomy l j with h|rfl|h
  · rw [Function.comp_apply,Fin.succAbove_of_castSucc_lt _ _ (Fin.castSucc_lt_succ_iff.mpr h.le),
      Function.update_of_ne h.ne]
    have he := Fin.insertNth_apply_succAbove (α := fun _ => Fin m) j.castSucc i u l
    rw [Fin.succAbove_of_castSucc_lt _ _ (Fin.strictMono_castSucc h)] at he
    exact he
  · rw [Function.comp_apply,Fin.succAbove_of_castSucc_lt _ _ (Fin.castSucc_lt_succ_iff.mpr le_rfl),
      Fin.insertNth_apply_same,Function.update_self]
  · rw [Function.comp_apply,Fin.succAbove_of_le_castSucc _ _ (show j.succ ≤ l.castSucc from h),
      Function.update_of_ne h.ne']
    have he := Fin.insertNth_apply_succAbove (α := fun _ => Fin m) j.castSucc i u l
    rw [Fin.succAbove_of_le_castSucc _ _ (Fin.strictMono_castSucc h).le] at he
    exact he

/-- A bad row with a nonsingular insertion would improve one of the
two choices made in selecting the row tuple. -/
lemma insertion_sign (A B : Matrix (Fin m) (Fin r) ℝ)
    (hA : TN A) (hB : TN B) (hsup : Supports A B)
    (s : ℝ) (hs : s = 1 ∨ s = -1) (hp : p < r) (u : Fin p → Fin m)
    (hu : Marked A B s hp u)
    (hmax : ∀ (q : ℕ) (hq : q < r) (v : Fin q → Fin m), Marked A B s hq v → q ≤ p)
    (hmin : ∀ v : Fin p → Fin m, Marked A B s hp v →
       (∑ j, (u j).val) ≤ ∑ j, (v j).val)
    (i : Fin m) (k : Fin (p+1))
    (he : StrictMono (Fin.insertNth (α := fun _ => Fin m) k i u))
    (hd : 0 < (A.submatrix (Fin.insertNth (α := fun _ => Fin m) k i u) (front hp)).det) :
    0 < alter s k * value B s i := by
  by_contra! hbad
  by_cases hlast : k = Fin.last p
  · subst k
    let e := Fin.insertNth (α := fun _ => Fin m) (Fin.last p) i u
    have heb : ∀ j, alter s j * value B s (e j) ≤ 0 := by
      intro j
      rcases (Fin.last p).eq_self_or_eq_succAbove j with hj | ⟨l,hj⟩
      · subst j
        unfold e
        rw [Fin.insertNth_apply_same]
        exact hbad
      · subst j
        unfold e
        rw [Fin.insertNth_apply_succAbove, Fin.succAbove_last_apply]
        exact hu.2.1 l
    rcases eq_or_lt_of_le (show p+1 ≤ r from hp) with hpr | hpr
    · subst r
      exact full_block B hB s hs e he (hsup _ e id he strictMono_id hd) heb
    · have hm : Marked A B s hpr e := by
        refine ⟨he, heb, Fin.last (p+1), ?_⟩
        rw [minor, Fin.succAbove_last]
        exact hd
      exact (Nat.not_succ_le_self p) (hmax _ hpr e hm)
  · obtain ⟨j,hj⟩ : ∃ j : Fin p, k = j.castSucc := by
      have hne : k.val ≠ p := fun h => hlast (Fin.ext h)
      exact ⟨⟨k.val,lt_of_le_of_ne (Nat.le_of_lt_succ k.isLt) hne⟩,Fin.ext rfl⟩
    subst k
    let e := Fin.insertNth (α := fun _ => Fin m) j.castSucc i u
    have hij : i < u j := by
      have h : j.castSucc < j.castSucc.succAbove j := by
        rw [Fin.succAbove_of_le_castSucc _ _ le_rfl]
        exact Fin.castSucc_lt_succ_iff.mpr le_rfl
      simpa only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove] using he h
    have hm : Marked A B s hp (Function.update u j i) := by
      have hrep : e ∘ j.succ.succAbove = Function.update u j i := insert_delete u i j
      refine ⟨hrep ▸ he.comp (Fin.strictMono_succAbove j.succ), ?_, ?_⟩
      · intro l
        by_cases hlj : l = j
        · subst l
          rw [Function.update_self]
          exact hbad
        · rw [Function.update_of_ne hlj]
          exact hu.2.1 l
      · rw [← hrep]
        exact delete_row A hA hp e he hd j.succ
    apply (hmin _ hm).not_gt
    refine Finset.sum_lt_sum (fun l _ => ?_) ⟨j,mem_univ _,?_⟩
    · by_cases hlj : l = j
      · subst l
        rw [Function.update_self]
        exact hij.le
      · rw [Function.update_of_ne hlj]
    · rw [Function.update_self]
      exact hij

/-- Extend the vector of unsigned minors by zero on the unused columns. -/
def weights (A : Matrix (Fin m) (Fin r) ℝ) (hp : p < r) (u : Fin p → Fin m)
    (j : Fin r) : ℝ :=
  if h : j.val < p+1 then minor A hp u ⟨j.val,h⟩ else 0

lemma weights_front (A : Matrix (Fin m) (Fin r) ℝ) (hp : p < r)
    (u : Fin p → Fin m) (j : Fin (p+1)) :
    weights A hp u (front hp j) = minor A hp u j := by
  unfold weights
  rw [dif_pos (show (front hp j).val < p+1 from j.isLt)]
  rfl

lemma expansion (A : Matrix (Fin m) (Fin r) ℝ) (hp : p < r)
    (u : Fin p → Fin m) (s : ℝ) (i : Fin m) (k : Fin (p+1)) :
    (∑ j, alter s j * weights A hp u j * A i j) =
      alter s k * (A.submatrix (Fin.insertNth (α := fun _ => Fin m) k i u) (front hp)).det := by
  have hshort : (∑ j : Fin (p+1), alter s j * minor A hp u j * A i (front hp j)) =
       ∑ j, alter s j * weights A hp u j * A i j := by
    refine Fintype.sum_of_injective (front hp) (front_mono hp).injective _ _ ?_ ?_
    · intro j hj
      have h : ¬ j.val < p+1 := fun h => hj ⟨⟨j.val,h⟩,Fin.ext rfl⟩
      rw [weights,dif_neg h,mul_zero,zero_mul]
    · intro j
      rw [weights_front]
      rfl
  rw [← hshort,Matrix.det_succ_row _ k, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.submatrix_apply,Fin.insertNth_apply_same,Matrix.submatrix_submatrix,
    Fin.insertNth_comp_succAbove,pow_add]
  have hsign : ((-1:ℝ)^k.val)^2 = 1 := by
    rw [← pow_mul, Nat.mul_comm, pow_mul, neg_one_sq, one_pow]
  unfold alter minor
  rcases sq_eq_one_iff.mp hsign with hk | hk <;> rw [hk] <;> ring

end MatrixMove

open MatrixMove

/-- Match the weak signs of the alternating sums for B by a nonzero,
nonnegative weighting of the same alternating signs for A.
A zero output for B must also be zero for the weighted sum for A. -/
theorem move_matrix {m r : ℕ} (hr : 0 < r) (A B : Matrix (Fin m) (Fin r) ℝ)
    (hA : TN A) (hB : TN B) (hsup : Supports A B)
    (s : ℝ) (hs : s = 1 ∨ s = -1) :
    ∃ w : Fin r → ℝ, (∀ j, 0 ≤ w j) ∧ (∃ j, 0 < w j) ∧
      ∀ i : Fin m, ((0 ≤ ∑ j, alter s j * B i j) → 0 ≤ ∑ j, alter s j * w j * A i j) ∧
        ((∑ j, alter s j * B i j) ≤ 0 → (∑ j, alter s j * w j * A i j) ≤ 0) := by
  obtain ⟨p,hp,u,hu,hmax,hmin⟩ := select_rows hr A B s
  refine ⟨weights A hp u,?_,?_,?_⟩
  · intro j
    unfold weights
    split
    · exact hA p _ _ hu.1 ((front_mono hp).comp (Fin.strictMono_succAbove _))
    · exact le_rfl
  · obtain ⟨j,hj⟩ := hu.2.2
    exact ⟨front hp j,by rw [weights_front]; exact hj⟩
  · intro i
    obtain ⟨k,hk⟩ := insert_mono u hu.1 i
    rw [expansion A hp u s i k]
    let e := Fin.insertNth (α := fun _ => Fin m) k i u
    by_cases he0 : (A.submatrix e (front hp)).det = 0
    · rw [he0, mul_zero]
      exact ⟨fun _ => le_rfl,fun _ => le_rfl⟩
    have he := strict_of_nonzero A hk he0
    have hd := lt_of_le_of_ne (hA _ e _ he (front_mono hp)) (Ne.symm he0)
    have h := insertion_sign A B hA hB hsup s hs hp u hu hmax hmin i k he hd
    rcases mul_pos_iff.mp h with hpos | hneg
    · exact ⟨fun _ => mul_nonneg hpos.1.le hd.le,fun hb => False.elim (hpos.2.not_ge hb)⟩
    · exact ⟨fun hb => False.elim (hneg.2.not_ge hb),
        fun _ => mul_nonpos_of_nonpos_of_nonneg hneg.1.le hd.le⟩

end Brady
end

#print axioms Brady.move_matrix
end

/- 10   Approx -/

section

/-!
# Interpolation up to a small error

Among all points whose distance from the destination is still at least
the prescribed distance, minimize that distance. Each allowed output
interval expands by a small multiple of the distance already travelled.
This allows derivatives of zero at active constraints.
-/

noncomputable section
namespace Brady
open Set Filter Topology

variable {n m q : ℕ} {t : Fin m → ℝ} {a b x : Fin n → ℝ}

theorem hasMove (hq : 1 ≤ q) : HasMove q := by
  intro m n r t ht x y hx hy s G hr hs hg
  obtain ⟨hA,hB,hAB⟩ := kernel_tn hq t ht x y G (hg.separated hx hy) hg.diff
  exact move_matrix hr _ _ hA hB hAB s hs

lemma local_lower {f : ℝ → ℝ} {d L R e : ℝ}
    (hd : HasDerivWithinAt f d (Icc (0:ℝ) 1) 0)
    (hL : L ≤ f 0) (he : 0 < e)
    (hr : L ≤ R) (hs : f 0 ≤ R → 0 ≤ d) :
    ∀ᶠ u in 𝓝[>] (0:ℝ), L ≤ f u + u*e := by
  rcases hL.eq_or_lt with h|h
  · have h' := hd.mono_of_mem_nhdsWithin (Icc_mem_nhdsGT zero_lt_one)
    rw [hasDerivWithinAt_iff_tendsto_slope,diff_singleton_eq_self
      (show (0:ℝ) ∉ Ioi (0:ℝ) by simp)] at h'
    have hn : -e < d := (neg_neg_of_pos he).trans_le (hs (h.ge.trans hr))
    filter_upwards [h'.eventually (lt_mem_nhds hn),self_mem_nhdsWithin] with u hu hu'
    rw [slope_def_field,sub_zero] at hu
    have hm := (lt_div_iff₀ (show (0:ℝ) < u from hu')).mp hu
    linarith
  · have hc : Tendsto f (𝓝[>] (0:ℝ)) (𝓝 (f 0)) :=
      (hd.mono_of_mem_nhdsWithin (Icc_mem_nhdsGT zero_lt_one)).continuousWithinAt
    filter_upwards [hc.eventually (lt_mem_nhds h),self_mem_nhdsWithin] with u hu hu'
    exact le_trans (le_of_lt hu) (le_add_of_nonneg_right (mul_nonneg (le_of_lt hu') he.le))

def Box (a b : Fin n → ℝ) : Set (Fin n → ℝ) :=
  {x | Monotone x ∧ ∀ i, x i ∈ uIcc (a i) (b i)}

lemma closed_all {α : Type} [TopologicalSpace α] {ι : Sort*}
    {p : α → ι → Prop} (h : ∀ i, IsClosed {v | p v i}) :
    IsClosed {v | ∀ i, p v i} := by
  rw [Set.setOf_forall]
  exact isClosed_iInter h

lemma box_compact (a b : Fin n → ℝ) : IsCompact (Box a b) := by
  have hc : IsCompact (Icc (fun i => min (a i) (b i)) (fun i => max (a i) (b i))) :=
    isCompact_Icc
  have hs : IsClosed {x : Fin n → ℝ | Monotone x} := by
    simp only [Monotone]
    exact closed_all fun i => closed_all fun j => closed_all fun _ =>
      isClosed_le (continuous_apply i) (continuous_apply j)
  have h : Box a b =
      {x : Fin n → ℝ | Monotone x} ∩
      Icc (fun i => min (a i) (b i)) (fun i => max (a i) (b i)) := by
    ext x
    simp only [Box,Set.mem_setOf_eq,Set.mem_inter_iff,Set.mem_Icc,Pi.le_def,
      Set.uIcc,forall_and]
  rw [h]
  exact hc.inter_left hs

def Approx (q : ℕ) (t : Fin m → ℝ) (a b : Fin n → ℝ) (R ε : ℝ) : Set (Fin n → ℝ) :=
  Box a b ∩ {x | R ≤ lengthTo b x ∧
    ∀ i, min (Phi q (t i) a) (Phi q (t i) b) ≤
        Phi q (t i) x + (lengthTo b a - lengthTo b x)*ε ∧
    Phi q (t i) x - (lengthTo b a - lengthTo b x)*ε ≤
        max (Phi q (t i) a) (Phi q (t i) b)}

lemma approx_compact (q : ℕ) (t : Fin m → ℝ) (a b : Fin n → ℝ) (R ε : ℝ) :
    IsCompact (Approx q t a b R ε) := by
  apply (box_compact a b).inter_right
  rw [Set.setOf_and]
  refine (isClosed_le continuous_const (continuous_lengthTo b)).inter (closed_all fun i => ?_)
  have hd := (continuous_const (y:=lengthTo b a) |>.sub (continuous_lengthTo b)).mul
    (continuous_const (y:=ε))
  rw [Set.setOf_and]
  exact (isClosed_le continuous_const ((continuous_Phi _ _).add hd)).inter
    (isClosed_le ((continuous_Phi _ _).sub hd) continuous_const)

lemma local_interval {f : ℝ → ℝ} {d L R b w e : ℝ}
    (hd : HasDerivWithinAt f d (Icc (0:ℝ) 1) 0)
    (hw : 0 ≤ w) (he : 0 < e) (hlb : L ≤ b) (hrb : b ≤ R)
    (hl : L ≤ f 0 + w) (hr : f 0 - w ≤ R)
    (hs : f 0 ≤ b → 0 ≤ d) (ht : b ≤ f 0 → d ≤ 0) :
    ∀ᶠ u in 𝓝[>] (0:ℝ), L ≤ f u + (w + u*e) ∧ f u - (w + u*e) ≤ R := by
  have h1 := local_lower (L:=L-w) hd (by linarith) he (by linarith : L-w ≤ b) hs
  have h2 := local_lower (f:=fun u => - f u) (L:=-R-w) (R:=-b) hd.neg
    (by linarith) he (by linarith)
    (fun h => neg_nonneg.mpr (ht (neg_le_neg_iff.mp h)))
  filter_upwards [h1,h2] with u hu hv
  constructor <;> linarith


lemma length_box {z : Fin n → ℝ} (h : ∀ i, z i ∈ uIcc (x i) (y i)) :
    lengthTo y z + lengthTo z x = lengthTo y x := by
  unfold lengthTo
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases mem_uIcc.mp (h i) with he|he
  · rw [abs_of_nonneg (sub_nonneg.mpr he.2),abs_of_nonneg (sub_nonneg.mpr he.1),
      abs_of_nonneg (sub_nonneg.mpr (he.1.trans he.2))]
    ring
  · rw [abs_of_nonpos (sub_nonpos.mpr he.1),abs_of_nonpos (sub_nonpos.mpr he.2),
      abs_of_nonpos (sub_nonpos.mpr (he.1.trans he.2))]
    ring

lemma length_nonneg (a b : Fin n → ℝ) : 0 ≤ lengthTo b a :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

lemma length_pos (h : x ≠ y) : 0 < lengthTo y x := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  exact Finset.sum_pos' (fun _ _ => abs_nonneg _) ⟨i,Finset.mem_univ _,
    abs_pos.mpr (sub_ne_zero.mpr hi.symm)⟩

@[simp] lemma length_same (a : Fin n → ℝ) : lengthTo a a = 0 := by simp [lengthTo]

theorem approx_at (hq : 1 ≤ q) (ht : StrictMono t) (ha : Monotone a) (hb : Monotone b)
    {R ε : ℝ} (hR : 0 ≤ R) (hD : R ≤ lengthTo b a) (he : 0 < ε) :
    ∃ x ∈ Approx q t a b R ε, lengthTo b x = R := by
  have hinit : a ∈ Approx q t a b R ε :=
    ⟨⟨ha,fun i => left_mem_uIcc⟩,hD,fun _ => by simp⟩
  obtain ⟨x,hx,hmin⟩ := (approx_compact q t a b R ε).exists_isMinOn ⟨a,hinit⟩
    (continuous_lengthTo b).continuousOn
  refine ⟨x,hx,le_antisymm ?_ hx.2.1⟩
  by_contra! h
  have hxb : x ≠ b := by
    rintro rfl
    rw [length_same] at h
    exact h.not_ge hR
  obtain ⟨z,c,hc,h0,hz,hd⟩ :=
    towards_of_move hq (hasMove hq) ht hx.1.1 hb hxb
  let w := (lengthTo b a - lengthTo b x)*ε
  have hw : 0 ≤ w := by
    apply mul_nonneg _ he.le
    rw [← length_box hx.1.2,add_sub_cancel_left]
    exact length_nonneg _ _
  have hs : ∀ᶠ u in 𝓝[>] (0:ℝ), ∀ i,
      min (Phi q (t i) a) (Phi q (t i) b) ≤ Phi q (t i) (z u) + (w + u*(c*ε)) ∧
      Phi q (t i) (z u) - (w + u*(c*ε)) ≤ max (Phi q (t i) a) (Phi q (t i) b) := by
    apply eventually_all.mpr
    intro i
    obtain ⟨d,hder,hlo,hup⟩ := hd i
    apply local_interval (b:=Phi q (t i) b) hder hw (mul_pos hc he)
      (min_le_right _ _) (le_max_right _ _)
    · rw [h0]
      exact (hx.2.2 i).1
    · rw [h0]
      exact (hx.2.2 i).2
    · simpa only [h0] using (show Phi q (t i) x ≤ Phi q (t i) b → 0 ≤ d from hlo)
    · simpa only [h0] using (show Phi q (t i) b ≤ Phi q (t i) x → d ≤ 0 from hup)
  have hsmall : ∀ᶠ u in 𝓝[>] (0:ℝ), R < lengthTo b x - u*c := by
    have hcont : Continuous (fun u => lengthTo b x - u*c) :=
      continuous_const.sub (continuous_id'.mul continuous_const)
    have hlt : R < lengthTo b x - (0:ℝ)*c := by simpa using h
    exact (hcont.continuousAt.tendsto.eventually (lt_mem_nhds hlt)).filter_mono
      nhdsWithin_le_nhds
  obtain ⟨u,hu,(hi : u ∈ Ioc (0:ℝ) 1),hr⟩ :=
    (hs.and ((eventually_mem_set.mpr (Ioc_mem_nhdsGT zero_lt_one)).and hsmall)).exists
  obtain ⟨hm,hb',hl⟩ := hz u ⟨hi.1.le,hi.2⟩
  have hv : z u ∈ Approx q t a b R ε := by
    refine ⟨⟨hm,fun i => uIcc_subset_uIcc_right (hx.1.2 i) (hb' i)⟩,?_,?_⟩
    · rw [hl]
      exact hr.le
    intro i
    have heq : (lengthTo b a - lengthTo b (z u))*ε = w + u*(c*ε) := by
      rw [hl]
      unfold w
      ring
    rw [heq]
    exact hu i
  exact (hmin hv).not_gt (hl.trans_lt (sub_lt_self _ (mul_pos hi.1 hc)))

end Brady

#print axioms Brady.approx_at
end
end

/- 11   Between -/

section

/-!
# Exact interpolation at a prescribed distance

The errors and the thresholds are independent indices of a family
of closed sets. Compactness removes both restrictions at once.
-/

noncomputable section
namespace Brady
open Set

variable {n q : ℕ} {a b : Fin n → ℝ}

theorem between (hq : 1 ≤ q) (ha : Monotone a) (hb : Monotone b)
    {R : ℝ} (hR : 0 ≤ R) (hD : R ≤ lengthTo b a) :
    ∃ x ∈ Box a b, lengthTo b x = R ∧
      ∀ t, Phi q t x ∈ uIcc (Phi q t a) (Phi q t b) := by
  classical
  let K := Box a b ∩ {x | lengthTo b x = R}
  have hK : IsCompact K := (box_compact a b).inter_right
    (isClosed_eq (continuous_lengthTo b) continuous_const)
  let ι := ℝ × {e : ℝ // 0 < e}
  let T (i : ι) : Set (Fin n → ℝ) :=
    {x | min (Phi q i.1 a) (Phi q i.1 b) ≤
      Phi q i.1 x + (lengthTo b a - R)*i.2.val ∧
      Phi q i.1 x - (lengthTo b a - R)*i.2.val ≤ max (Phi q i.1 a) (Phi q i.1 b)}
  have hTc (i : ι) : IsClosed (T i) := by
    unfold T
    rw [Set.setOf_and]
    exact (isClosed_le continuous_const ((continuous_Phi _ _).add continuous_const)).inter
      (isClosed_le ((continuous_Phi _ _).sub continuous_const) continuous_const)
  have hf (u : Finset ι) : (K ∩ ⋂ i ∈ u, T i).Nonempty := by
    have he : ∃ e : ℝ, 0 < e ∧ ∀ i ∈ u, e ≤ i.2.val := by
      by_cases hn : u.Nonempty
      · obtain ⟨i,_,hi⟩ := u.exists_min_image (fun i => i.2.val) hn
        exact ⟨_,i.2.property,hi⟩
      · exact ⟨1,one_pos,fun i hi => (hn ⟨i,hi⟩).elim⟩
    obtain ⟨e,he,hele⟩ := he
    let v := u.image (fun i => i.1)
    obtain ⟨x,hx,hxR⟩ := approx_at hq (v.orderEmbOfFin rfl).strictMono ha hb hR hD he
    refine ⟨x,⟨hx.1,hxR⟩,mem_iInter₂.mpr fun i hi => ?_⟩
    have hi' : i.1 ∈ Set.range (v.orderEmbOfFin rfl) := by
      rw [Finset.range_orderEmbOfFin]
      exact Finset.mem_image_of_mem _ hi
    obtain ⟨j,hj⟩ := hi'
    have h := hx.2.2 j
    rw [hj,hxR] at h
    have hh := mul_le_mul_of_nonneg_left (hele i hi) (sub_nonneg.mpr hD)
    exact ⟨h.1.trans (add_le_add le_rfl hh), (sub_le_sub_left hh _).trans h.2⟩
  obtain ⟨x,⟨hx,hxR⟩,hxT⟩ := hK.inter_iInter_nonempty T hTc hf
  refine ⟨x,hx,hxR,fun t => ?_⟩
  have h (e : ℝ) (he : 0 < e) :
      min (Phi q t a) (Phi q t b) ≤ Phi q t x + (lengthTo b a - R)*e ∧
      Phi q t x - (lengthTo b a - R)*e ≤ max (Phi q t a) (Phi q t b) :=
    mem_iInter.mp hxT (t,⟨e,he⟩)
  change min _ _ ≤ _ ∧ _ ≤ max _ _
  constructor <;> apply le_of_forall_pos_le_add <;> intro δ hδ <;>
    obtain ⟨e,he,he'⟩ := exists_pos_mul_lt hδ (lengthTo b a - R) <;>
    have hh := h e he <;> linarith

end Brady

#print axioms Brady.between
end
end

/- 12   Chain -/

section

/-!
# Continuous monotone paths in compact intervals with a strict rank

A maximal chain is compact because each comparability section is closed.
Its rank image is an interval by order density. A continuous injection
from a compact space into the real line is a homeomorphism onto its image.
-/

noncomputable section
namespace Brady
open Set

variable {α : Type*} [TopologicalSpace α] [T2Space α]

private theorem compact_chain {K : Set α} (hK : IsCompact K)
    (r : α → α → Prop) (hr : ∀ a, r a a)
    (hc : ∀ b, IsClosed {a | r a b ∨ r b a}) :
    ∃ C : Set α, C ⊆ K ∧ IsCompact C ∧
      (∀ a ∈ C, ∀ b ∈ C, r a b ∨ r b a) ∧
      ∀ a ∈ K, (∀ b ∈ C, r a b ∨ r b a) → a ∈ C := by
  classical
  let S : Set (Set α) := {C | C ⊆ K ∧ ∀ a ∈ C, ∀ b ∈ C, r a b ∨ r b a}
  have hub : ∀ c ⊆ S, IsChain (· ⊆ ·) c → ∃ B ∈ S, ∀ s ∈ c, s ⊆ B := by
    intro c hs ht
    refine ⟨⋃₀ c, ⟨?_, ?_⟩, fun s h => subset_sUnion_of_mem h⟩
    · intro a ha
      obtain ⟨s,hs',ha⟩ := mem_sUnion.mp ha
      exact (hs hs').1 ha
    · intro a ha b hb
      obtain ⟨s,hs',ha⟩ := mem_sUnion.mp ha
      obtain ⟨t,ht',hb⟩ := mem_sUnion.mp hb
      obtain ⟨w,hw,hsw,htw⟩ := ht.directedOn s hs' t ht'
      exact (hs hw).2 a (hsw ha) b (htw hb)
  obtain ⟨C,hC⟩ := zorn_subset S hub
  obtain ⟨hsub,hord⟩ := hC.1
  have hfull : ∀ a ∈ K, (∀ b ∈ C, r a b ∨ r b a) → a ∈ C := by
    intro a ha hb
    have hins : insert a C ∈ S := by
      refine ⟨insert_subset ha hsub, ?_⟩
      intro b hbi d hdi
      rcases mem_insert_iff.mp hbi with hba | hb' <;>
        rcases mem_insert_iff.mp hdi with hda | hd
      · subst b d
        exact Or.inl (hr _)
      · subst b
        exact hb _ hd
      · subst d
        exact (hb _ hb').symm
      · exact hord _ hb' _ hd
    exact hC.2 hins (subset_insert _ _) (mem_insert _ _)
  refine ⟨C,hsub,hK.of_isClosed_subset ?_ hsub,hord,hfull⟩
  apply isClosed_of_closure_subset
  intro a ha
  apply hfull a (closure_minimal hsub hK.isClosed ha)
  intro b hb
  exact closure_minimal (fun z hz => hord z hz b hb) (hc b) ha

/-- On a compact ordered interval, closed comparability sections, a
continuous strict rank and strict interpolation give a continuous path.
The path is defined on the whole real line and is constant outside [0,1]. -/
theorem compact_rank_path {K : Set α} (hK : IsCompact K)
    (r : α → α → Prop) (hr : ∀ a, r a a)
    (ht : ∀ {a b c}, r a b → r b c → r a c)
    (hc : ∀ b, IsClosed {a | r a b ∨ r b a})
    (ρ : α → ℝ) (hρ : Continuous ρ)
    (hstrict : ∀ a ∈ K, ∀ b ∈ K, r a b → a ≠ b → ρ a < ρ b)
    (hbetween : ∀ a ∈ K, ∀ b ∈ K, r a b → a ≠ b →
      ∃ c ∈ K, r a c ∧ r c b ∧ a ≠ c ∧ c ≠ b)
    {x y : α} (hx : x ∈ K) (hy : y ∈ K) (hends : ∀ a ∈ K, r x a ∧ r a y) :
    ∃ γ : ℝ → α, Continuous γ ∧ γ 0 = x ∧ γ 1 = y ∧
      (∀ t, γ t ∈ K) ∧ (∀ s t, s ≤ t → r (γ s) (γ t)) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, ρ (γ t) = ρ x + (ρ y - ρ x) * t := by
  classical
  obtain ⟨C,hsub,hcomp,hord,hfull⟩ := compact_chain hK r hr hc
  have hx' := hfull x hx (fun a ha => Or.inl (hends a (hsub ha)).1)
  have hy' := hfull y hy (fun a ha => Or.inr (hends a (hsub ha)).2)
  have hle : ∀ {a b}, a ∈ C → b ∈ C → ρ a ≤ ρ b → r a b := by
    intro a b ha hb hab
    rcases hord a ha b hb with h | h
    · exact h
    by_cases he : b = a
    · subst b
      exact hr a
    exact False.elim (hab.not_gt (hstrict b (hsub hb) a (hsub ha) h he))
  have heq : ∀ {a b}, a ∈ C → b ∈ C → ρ a = ρ b → a = b := by
    intro a b ha hb hab
    by_contra hne
    exact hab.not_lt (hstrict a (hsub ha) b (hsub hb) (hle ha hb hab.le) hne)
  have hrange : ∀ q : ℝ, ρ x ≤ q → q ≤ ρ y → ∃ z : C, ρ z = q := by
    intro q hxq hqy
    have hlow : IsCompact (C ∩ {a | ρ a ≤ q}) :=
      hcomp.inter_right (isClosed_le hρ continuous_const)
    have hupp : IsCompact (C ∩ {a | q ≤ ρ a}) :=
      hcomp.inter_right (isClosed_le continuous_const hρ)
    obtain ⟨a,⟨ha,haq⟩,hmax⟩ := hlow.exists_isMaxOn ⟨x,hx',hxq⟩ hρ.continuousOn
    obtain ⟨b,⟨hb,hqb⟩,hmin⟩ := hupp.exists_isMinOn ⟨y,hy',hqy⟩ hρ.continuousOn
    change ρ a ≤ q at haq
    change q ≤ ρ b at hqb
    rcases haq.eq_or_lt with he | haq
    · exact ⟨⟨a,ha⟩,he⟩
    rcases hqb.eq_or_lt with he | hqb
    · exact ⟨⟨b,hb⟩, he.symm⟩
    have hab : ρ a < ρ b := haq.trans hqb
    have hne : a ≠ b := fun h => hab.ne (congrArg ρ h)
    obtain ⟨c,hc',hac,hcb,hac',hcb'⟩ :=
      hbetween a (hsub ha) b (hsub hb) (hle ha hb hab.le) hne
    have hcC : c ∈ C := by
      apply hfull c hc'
      intro d hd
      rcases le_total (ρ d) q with h | h
      · exact Or.inr (ht (hle hd ha (hmax ⟨hd,h⟩)) hac)
      · exact Or.inl (ht hcb (hle hb hd (hmin ⟨hd,h⟩)))
    rcases le_total (ρ c) q with h | h
    · exact False.elim ((hstrict a (hsub ha) c hc' hac hac').not_ge (hmax ⟨hcC,h⟩))
    · exact False.elim ((hstrict c hc' b (hsub hb) hcb hcb').not_ge (hmin ⟨hcC,h⟩))
  have hxy : ρ x ≤ ρ y := by
    by_cases he : x = y
    · exact le_of_eq (congrArg ρ he)
    exact (hstrict x hx y hy (hends x hx).2 he).le
  let q : ℝ → ℝ := fun t => max (ρ x) (min (ρ y) (ρ x + (ρ y - ρ x) * t))
  have hq : Continuous q :=
    continuous_const.max
      (continuous_const.min (continuous_const.add (continuous_const.mul continuous_id')))
  have hmq : Monotone q := by
    intro s t hst
    exact max_le_max le_rfl (min_le_min le_rfl
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left hst (sub_nonneg.mpr hxy))))
  have hex (t : ℝ) : ∃ z : C, ρ z = q t :=
    hrange _ (le_max_left _ _) (max_le hxy (min_le_left _ _))
  choose g hg using hex
  haveI : CompactSpace C := isCompact_iff_compactSpace.mp hcomp
  let f : C → ℝ := fun a => ρ a
  have hf : Continuous f := hρ.comp continuous_subtype_val
  have hfi : Function.Injective f := fun a b h => Subtype.ext (heq a.property b.property h)
  have hgcont : Continuous g := by
    rw [(hf.isClosedEmbedding hfi).isEmbedding.continuous_iff]
    have hfg : f ∘ g = q := funext hg
    exact hfg.symm ▸ hq
  refine ⟨fun t => (g t).val, continuous_subtype_val.comp hgcont, ?_, ?_,
    fun t => hsub (g t).property, ?_, ?_⟩
  · exact heq (g 0).property hx' ((hg 0).trans (by simp [q,min_eq_right hxy]))
  · exact heq (g 1).property hy' ((hg 1).trans (by simp [q,max_eq_right hxy]))
  · intro s t hst
    apply hle (g s).property (g t).property
    rw [hg s,hg t]
    exact hmq hst
  · intro t ht'
    have h₀ := mul_nonneg (sub_nonneg.mpr hxy) ht'.1
    have h₁ := mul_le_of_le_one_right (sub_nonneg.mpr hxy) ht'.2
    rw [hg t]
    exact (max_eq_right (le_min hxy (le_add_of_nonneg_right h₀))).trans
      (min_eq_right (by linarith))

end Brady

#print axioms Brady.compact_rank_path
end
end

/- 13   Path -/

section

/-!
# Simultaneous monotone interpolation

All coordinate functions and all threshold sums point towards their
own terminal values. No comparison of the endpoints is assumed.
-/

noncomputable section
namespace Brady
open Set

variable {n q : ℕ} {a b x y z : Fin n → ℝ}

/-- The orders of the observables are oriented toward their values at b. -/
def Toward (q : ℕ) (b x y : Fin n → ℝ) : Prop :=
  (∀ i, y i ∈ uIcc (x i) (b i)) ∧
  (∀ t, Phi q t y ∈ uIcc (Phi q t x) (Phi q t b))

theorem Toward.refl (q : ℕ) (b x : Fin n → ℝ) : Toward q b x x :=
  ⟨fun _ => left_mem_uIcc,fun _ => left_mem_uIcc⟩

theorem Toward.terminal (q : ℕ) (b x : Fin n → ℝ) : Toward q b x b :=
  ⟨fun _ => right_mem_uIcc,fun _ => right_mem_uIcc⟩

theorem Toward.trans (h : Toward q b x y) (g : Toward q b y z) : Toward q b x z :=
  ⟨fun i => uIcc_subset_uIcc_right (h.1 i) (g.1 i),
   fun t => uIcc_subset_uIcc_right (h.2 t) (g.2 t)⟩

private lemma uIcc_step {w x y z : ℝ} (h : y ∈ uIcc w z) (g : x ∈ uIcc w y) :
    y ∈ uIcc x z := by
  rw [mem_uIcc] at *
  rcases h with h|h <;> rcases g with g|g
  · exact Or.inl ⟨g.2,h.2⟩
  · exact Or.inl ⟨g.2.trans h.1,h.2⟩
  · exact Or.inr ⟨h.1,h.2.trans g.1⟩
  · exact Or.inr ⟨h.1,g.1⟩

theorem Toward.insert (h : Toward q b x y) (g : Toward q y x z) :
    Toward q b x z ∧ Toward q b z y :=
  ⟨⟨fun i => uIcc_subset_uIcc_left (h.1 i) (g.1 i),
     fun t => uIcc_subset_uIcc_left (h.2 t) (g.2 t)⟩,
   ⟨fun i => uIcc_step (h.1 i) (g.1 i),fun t => uIcc_step (h.2 t) (g.2 t)⟩⟩

private lemma closed_uIcc {α : Type*} [TopologicalSpace α]
    {f g : α → ℝ} (hf : Continuous f) (hg : Continuous g) (v : ℝ) :
    IsClosed {x | f x ∈ uIcc (g x) v} := by
  change IsClosed {x | min (g x) v ≤ f x ∧ f x ≤ max (g x) v}
  rw [setOf_and]
  exact (isClosed_le (hg.min continuous_const) hf).inter
    (isClosed_le hf (hg.max continuous_const))

theorem closed_toward (q : ℕ) (b x : Fin n → ℝ) :
    IsClosed {y | Toward q b x y} := by
  unfold Toward
  rw [setOf_and]
  exact (closed_all fun i => closed_uIcc (continuous_apply i) continuous_const _).inter
    (closed_all fun _ => closed_uIcc (continuous_Phi _ _) continuous_const _)

theorem closed_toward_rev (q : ℕ) (b y : Fin n → ℝ) :
    IsClosed {x | Toward q b x y} := by
  unfold Toward
  rw [setOf_and]
  exact (closed_all fun i => closed_uIcc continuous_const (continuous_apply i) _).inter
    (closed_all fun _ => closed_uIcc continuous_const (continuous_Phi _ _) _)

theorem simultaneous_path (hq : 1 ≤ q) (ha : Monotone a) (hb : Monotone b) :
    ∃ γ : ℝ → Fin n → ℝ, Continuous γ ∧ γ 0 = a ∧ γ 1 = b ∧
      (∀ t, Monotone (γ t)) ∧ (∀ t, Toward q b a (γ t)) ∧
      (∀ s t, s ≤ t → Toward q b (γ s) (γ t)) ∧
      ∀ s ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1, s ≤ t →
        lengthTo (γ t) (γ s) = (t-s)*lengthTo b a := by
  let K := Box a b ∩ {x | Toward q b a x}
  have hK : IsCompact K := (box_compact a b).inter_right (closed_toward q b a)
  have h0 : a ∈ K := ⟨⟨ha,fun _ => left_mem_uIcc⟩,Toward.refl _ _ _⟩
  have h1 : b ∈ K := ⟨⟨hb,fun _ => right_mem_uIcc⟩,Toward.terminal _ _ _⟩
  have hi : ∀ x ∈ K, ∀ y ∈ K, Toward q b x y → x ≠ y →
      ∃ z ∈ K, Toward q b x z ∧ Toward q b z y ∧ x ≠ z ∧ z ≠ y := by
    intro x hx y hy hxy hne
    have hp := length_pos hne
    obtain ⟨z,hz,hr,ht⟩ := between hq hx.1.1 hy.1.1 (R:=lengthTo y x/2)
      (by linarith) (by linarith)
    obtain ⟨h1',h2'⟩ := hxy.insert (z:=z) ⟨hz.2,ht⟩
    have haz := Toward.trans hx.2 h1'
    refine ⟨z,⟨⟨hz.1,haz.1⟩,haz⟩,h1',h2',?_,?_⟩
    · rintro rfl
      linarith
    · rintro rfl
      rw [length_same] at hr
      linarith
  have hs : ∀ x ∈ K, ∀ y ∈ K, Toward q b x y → x ≠ y → -lengthTo b x < -lengthTo b y := by
    intro x hx y hy hxy hne
    rw [← length_box hxy.1]
    exact neg_lt_neg (lt_add_of_pos_right _ (length_pos hne))
  have hc : ∀ y, IsClosed {x | Toward q b x y ∨ Toward q b y x} := fun y =>
    (closed_toward_rev q b y).union (closed_toward q b y)
  obtain ⟨γ,hγ,hγ0,hγ1,hmem,hstep,hρ⟩ := compact_rank_path hK (Toward q b)
    (Toward.refl q b) (fun h g => h.trans g) hc (fun x => -lengthTo b x)
    (continuous_lengthTo b).neg hs hi h0 h1 (fun _ hx => ⟨hx.2,Toward.terminal _ _ _⟩)
  refine ⟨γ,hγ,hγ0,hγ1,fun t => (hmem t).1.1,fun t => (hmem t).2,hstep,?_⟩
  intro s hs' t ht' hst
  have hl := length_box (hstep s t hst).1
  have hρs := hρ s hs'
  have hρt := hρ t ht'
  simp only [length_same] at hρs hρt
  linarith

end Brady

#print axioms Brady.simultaneous_path
end
end

/- 14   Convex -/

section

/-!
# The analytic characterization of higher convex order

For two empirical laws, repeated integration by parts expresses the gap between
their sums of a smooth function as a pairing of the truncated-power gap with
the highest derivative. The lower moments cancel all boundary terms.
Conversely every continuous function is such a derivative, so testing against
the positive part of the gap detects any pointwise failure of the order.

To allow a possibly discontinuous highest derivative, we apply the smooth
tests to translated differences of a primitive and differentiate the resulting
monotone sum.
-/

open Set MeasureTheory
open scoped Interval
noncomputable section
namespace Brady

/-- In degree one, the smooth tests detect coordinatewise order on sorted lists. -/
theorem first_iff {n : ℕ} {x y : Fin n → ℝ} (hx : Monotone x) (hy : Monotone y) :
    HigherOrder 1 x y ↔ ∀ i, x i ≤ y i := by
  constructor
  · intro h i
    by_contra! hi
    have hd : 0 < x i - y i := sub_pos.mpr hi
    let f : ℝ → ℝ := fun u => Real.smoothTransition ((u - y i) / (x i - y i))
    have hf : ContDiff ℝ (1 : ℕ) f :=
      Real.smoothTransition.contDiff.comp
        ((contDiff_id.sub (contDiff_const (c := y i))).div_const (x i - y i))
    have hmono : Monotone f := fun _ _ hab =>
      Real.smoothTransition.monotone (div_le_div_of_nonneg_right (sub_le_sub hab le_rfl) hd.le)
    have hzero : ∀ u ≤ y i, f u = 0 := fun _ hu =>
      Real.smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hu) hd.le)
    have hone : ∀ u ≥ x i, f u = 1 := by
      intro u hu
      apply Real.smoothTransition.one_of_one_le
      exact (le_div_iff₀ hd).mpr (by simpa only [one_mul] using sub_le_sub hu (le_refl (y i)))
    have hsum := h f hf (fun u => by rw [iteratedDeriv_one]; exact hmono.deriv_nonneg)
    apply (not_lt_of_ge hsum)
    apply Finset.sum_lt_sum
    · intro j _
      rcases le_total j i with hji | hij
      · rw [hzero _ (hy hji)]
        exact Real.smoothTransition.nonneg _
      · rw [hone _ (hx hij)]
        exact Real.smoothTransition.le_one _
    · exact ⟨i, Finset.mem_univ i, by rw [hzero _ le_rfl, hone _ le_rfl]; exact zero_lt_one⟩
  · intro h f hf hder
    have hmono : Monotone f := monotone_of_deriv_nonneg
      (hf.differentiable (by simp)) (by simpa only [iteratedDeriv_one] using hder)
    exact Finset.sum_le_sum fun i _ => hmono (h i)

private theorem power_vanish {d r : ℕ} (h : d < r) :
    iteratedDeriv r (fun t : ℝ => t ^ d) = fun _ => (0 : ℝ) := by
  induction r generalizing d with
  | zero => exact (Nat.not_lt_zero d h).elim
  | succ r ih =>
    cases d with
    | zero =>
      cases r with
      | zero => rw [iteratedDeriv_succ, iteratedDeriv_zero]; simp only [pow_zero, deriv_const']
      | succ r => rw [iteratedDeriv_succ, ih (Nat.succ_pos r), deriv_const']
    | succ d =>
      have hd : deriv (fun t : ℝ => t ^ (d + 1)) = fun t => ((d + 1 : ℕ) : ℝ) * t ^ d := by
        funext t
        simpa only [Nat.add_sub_cancel] using (hasDerivAt_pow (d + 1) t).deriv
      rw [iteratedDeriv_succ', hd]
      funext t
      have hc : ContDiff ℝ r (fun u : ℝ => u ^ d) := contDiff_id.pow d
      rw [iteratedDeriv_const_mul hc.contDiffAt, ih (Nat.lt_of_succ_lt_succ h), mul_zero]

private theorem lower_moments {n q : ℕ} {x y : Fin n → ℝ}
    (h : HigherOrder (q + 1) x y) : Moments q x y := by
  intro d hd
  have hc : ContDiff ℝ (q + 1 : ℕ) (fun u : ℝ => u ^ d) := contDiff_id.pow d
  have hz := power_vanish (Nat.lt_succ_of_le hd)
  apply le_antisymm
  · exact h (fun z => z ^ d) hc (fun _ => by rw [hz])
  · have hh := h (fun z => -(z ^ d)) hc.neg
      (fun _ => by rw [iteratedDeriv_fun_neg, hz, neg_zero])
    simpa only [Finset.sum_neg_distrib, neg_le_neg_iff] using hh

private theorem primitive_step {k : ℕ} {u : ℝ → ℝ} (hu : ContDiff ℝ k u) :
    ∃ f : ℝ → ℝ, ContDiff ℝ (k + 1 : ℕ) f ∧ deriv f = u := by
  let f : ℝ → ℝ := fun t => ∫ w in (0 : ℝ)..t, u w
  have hf : ∀ t, HasDerivAt f (u t) t := fun t =>
    intervalIntegral.integral_hasDerivAt_right (hu.continuous.intervalIntegrable 0 t)
      hu.continuous.aestronglyMeasurable.stronglyMeasurableAtFilter hu.continuous.continuousAt
  have hdf : deriv f = u := funext fun t => (hf t).deriv
  refine ⟨f, ?_, hdf⟩
  rw [Nat.cast_succ, contDiff_succ_iff_deriv]
  exact ⟨fun t => (hf t).differentiableAt, fun ht => (WithTop.coe_ne_top ht).elim,
    by rw [hdf]; exact hu⟩

private theorem primitive_exists (k : ℕ) {g : ℝ → ℝ} (hg : Continuous g) :
    ∃ f : ℝ → ℝ, ContDiff ℝ k f ∧ iteratedDeriv k f = g := by
  induction k with
  | zero => exact ⟨g, by simpa using hg, iteratedDeriv_zero⟩
  | succ k ih =>
    obtain ⟨u, hu, hder⟩ := ih
    obtain ⟨f, hf, hdf⟩ := primitive_step hu
    exact ⟨f, hf, by rw [iteratedDeriv_succ', hdf, hder]⟩

private theorem shifted_moments {n q : ℕ} {x y : Fin n → ℝ} (h : Moments q x y) (a : ℝ) :
    (∑ i, (x i - a) ^ q) = ∑ i, (y i - a) ^ q := by
  simp only [sub_eq_add_neg, add_pow]
  rw [Finset.sum_comm, Finset.sum_comm (s := Finset.univ)]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_mul,
    h j (Nat.le_of_lt_succ (Finset.mem_range.mp hj))]

/-- The Taylor remainder multiplied by the factorial of its degree. -/
private def remainder (q : ℕ) (f : ℝ → ℝ) (a z : ℝ) : ℝ :=
  ∫ t in a..z, (z - t) ^ q * iteratedDeriv (q + 1) f t

private theorem remainder_step {q : ℕ} {f : ℝ → ℝ}
    (hf : ContDiff ℝ (q + 1 + 1 : ℕ) f) (a z : ℝ) :
    remainder (q + 1) f a z = (q + 1 : ℝ) * remainder q f a z -
      (z - a) ^ (q + 1) * iteratedDeriv (q + 1) f a := by
  obtain ⟨hc, hd⟩ := contDiff_nat_iff_iteratedDeriv.mp hf
  have hu : ∀ t ∈ [[a, z]], HasDerivAt (fun u : ℝ => (z - u) ^ (q + 1))
      (-(q + 1 : ℝ) * (z - t) ^ q) t := by
    intro t _
    convert ((hasDerivAt_id' t).const_sub z).pow (q + 1) using 1
    simp only [Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel]
    ring
  have hv : ∀ t ∈ [[a, z]], HasDerivAt (iteratedDeriv (q + 1) f)
      (iteratedDeriv (q + 1 + 1) f t) t := by
    intro t _
    rw [iteratedDeriv_succ (n := q + 1)]
    exact (hd _ (Nat.lt_succ_self (q + 1)) t).hasDerivAt
  have hu' : Continuous (fun t : ℝ => -(q + 1 : ℝ) * (z - t) ^ q) :=
    continuous_const.mul ((continuous_const.sub continuous_id).pow q)
  unfold remainder
  rw [intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (u' := fun t : ℝ => -(q + 1 : ℝ) * (z - t) ^ q)
    (v' := iteratedDeriv (q + 1 + 1) f) hu hv (hu'.intervalIntegrable _ _)
    ((hc _ le_rfl).intervalIntegrable _ _)]
  simp only [sub_self, zero_pow (Nat.succ_ne_zero _), zero_mul, mul_assoc,
    intervalIntegral.integral_const_mul]
  ring

/-- Subtract before expanding Taylor's formula. At every integration by parts
the boundary term disappears by the corresponding centered moment identity. -/
private theorem remainder_gap {q n : ℕ} {x y : Fin n → ℝ}
    (hm : Moments q x y) {f : ℝ → ℝ} (hf : ContDiff ℝ (q + 1 : ℕ) f) (a : ℝ) :
    (∑ i, remainder q f a (x i)) - (∑ i, remainder q f a (y i)) =
      (q.factorial : ℝ) * ((∑ i, f (x i)) - ∑ i, f (y i)) := by
  induction q with
  | zero =>
    have h1 : ContDiff ℝ 1 f := by simpa using hf
    have hval (z : ℝ) : remainder 0 f a z = f z - f a := by
      simp only [remainder, pow_zero, one_mul, Nat.zero_add, iteratedDeriv_one]
      exact intervalIntegral.integral_deriv_of_contDiffOn_uIcc h1.contDiffOn
    simp only [hval, Finset.sum_sub_distrib, sub_sub_sub_cancel_right, Nat.factorial_zero,
      Nat.cast_one, one_mul]
  | succ q ih =>
    have h1 : ContDiff ℝ (q + 1 : ℕ) f := hf.of_le (by exact_mod_cast Nat.le_succ (q + 1))
    have hm' : Moments q x y := fun j hj => hm j (Nat.le_succ_of_le hj)
    simp only [remainder_step hf, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
    rw [shifted_moments hm a, sub_sub_sub_cancel_right, ← mul_sub, ih hm' h1,
      Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, mul_assoc]

private theorem continuous_kernel (q : ℕ) (z : ℝ) : Continuous (fun t => hinge q t z) :=
  ((continuous_const.sub continuous_id).max continuous_const).pow q

private theorem continuous_sum {n : ℕ} (q : ℕ) (x : Fin n → ℝ) :
    Continuous (fun t => Phi q t x) :=
  continuous_finset_sum _ fun i _ => continuous_kernel q (x i)

/-- A truncated power allows the varying upper endpoint to be replaced by a
common one without changing the remainder. -/
private theorem hinge_remainder {q : ℕ} (hq : 1 ≤ q)
    {f : ℝ → ℝ} (hf : ContDiff ℝ (q + 1 : ℕ) f)
    {a b z : ℝ} (hz : z ∈ Icc a b) :
    (∫ t in a..b, hinge q t z * iteratedDeriv (q + 1) f t) = remainder q f a z := by
  have hc := (continuous_kernel q z).mul (hf.continuous_iteratedDeriv (q + 1) le_rfl)
  have hz' : (∫ t in z..b, hinge q t z * iteratedDeriv (q + 1) f t) = 0 := by
    calc
      _ = ∫ _ in z..b, (0 : ℝ) := by
        apply intervalIntegral.integral_congr
        rw [uIcc_of_le hz.2]
        intro t ht
        simp only [hinge, max_eq_right (sub_nonpos.mpr ht.1), zero_pow (Nat.ne_of_gt hq), zero_mul]
      _ = 0 := by simp
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable a z) (hc.intervalIntegrable z b), hz', add_zero]
  unfold remainder
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le hz.1]
  intro t ht
  simp only [hinge, max_eq_left (sub_nonneg.mpr ht.2)]

private theorem phi_integral {q n : ℕ} (hq : 1 ≤ q) {x : Fin n → ℝ}
    {f : ℝ → ℝ} (hf : ContDiff ℝ (q + 1 : ℕ) f) {a b : ℝ} (hx : ∀ i, x i ∈ Icc a b) :
    (∫ t in a..b, Phi q t x * iteratedDeriv (q + 1) f t) =
      ∑ i, remainder q f a (x i) := by
  have hc := hf.continuous_iteratedDeriv (q + 1) le_rfl
  simp only [Phi, Finset.sum_mul]
  rw [intervalIntegral.integral_finset_sum
    (f := fun i t => hinge q t (x i) * iteratedDeriv (q + 1) f t)
    (fun i _ => ((continuous_kernel q (x i)).mul hc).intervalIntegrable a b)]
  exact Finset.sum_congr rfl fun i _ => hinge_remainder hq hf (hx i)

/-- A pairing identity for the difference of the two empirical measures. -/
private theorem pairing {q n : ℕ} (hq : 1 ≤ q) {x y : Fin n → ℝ} (hm : Moments q x y)
    {a b : ℝ} (hx : ∀ i, x i ∈ Icc a b) (hy : ∀ i, y i ∈ Icc a b)
    {f : ℝ → ℝ} (hf : ContDiff ℝ (q + 1 : ℕ) f) :
    (∫ t in a..b, (Phi q t x - Phi q t y) * iteratedDeriv (q + 1) f t) =
      (q.factorial : ℝ) * ((∑ i, f (x i)) - ∑ i, f (y i)) := by
  have hc := hf.continuous_iteratedDeriv (q + 1) le_rfl
  simp only [sub_mul]
  rw [intervalIntegral.integral_sub
    (((continuous_sum q x).mul hc).intervalIntegrable a b)
    (((continuous_sum q y).mul hc).intervalIntegrable a b),
    phi_integral hq hf hx, phi_integral hq hf hy, remainder_gap hm hf]

private theorem covering {n : ℕ} (x y : Fin n → ℝ) (t : ℝ) :
    ∃ a b, a < b ∧ t ∈ Icc a b ∧ (∀ i, x i ∈ Icc a b) ∧ (∀ i, y i ∈ Icc a b) := by
  let s : Set ℝ := insert t (range x ∪ range y)
  have hs : s.Finite := ((finite_range x).union (finite_range y)).insert t
  obtain ⟨a, ha⟩ := hs.bddBelow
  obtain ⟨b, hb⟩ := hs.bddAbove
  have hin (z : ℝ) (hz : z ∈ s) : z ∈ Icc (a - 1) b :=
    ⟨(sub_le_self _ zero_le_one).trans (ha hz), hb hz⟩
  have ht : t ∈ s := mem_insert _ _
  exact ⟨a - 1, b, (sub_lt_self a zero_lt_one).trans_le ((ha ht).trans (hb ht)),
    hin t ht, fun i => hin _ (Or.inr (Or.inl (mem_range_self i))),
    fun i => hin _ (Or.inr (Or.inr (mem_range_self i)))⟩

/-- Higher convex order on equal-weight finite lists is equivalent to the
lower moment identities and comparison of every truncated power. -/
theorem convex_iff {q n : ℕ} (hq : 1 ≤ q) (x y : Fin n → ℝ) :
    HigherOrder (q + 1) x y ↔ Moments q x y ∧ HOrder q x y := by
  constructor
  · intro h
    have hm := lower_moments h
    refine ⟨hm, ?_⟩
    intro t
    by_contra! ht
    obtain ⟨a, b, hab, ht', hx, hy⟩ := covering x y t
    let d : ℝ → ℝ := fun u => Phi q u x - Phi q u y
    let g : ℝ → ℝ := fun u => max (d u) 0
    have hc : Continuous d := (continuous_sum q x).sub (continuous_sum q y)
    have hg : Continuous g := hc.max continuous_const
    obtain ⟨f, hf, he⟩ := primitive_exists (q + 1) hg
    have hsum := h f hf (fun _ => by rw [he]; exact le_max_right _ _)
    have hpos : 0 < ∫ u in a..b, d u * g u := by
      apply intervalIntegral.integral_pos hab (hc.mul hg).continuousOn
      · intro u _
        rcases le_total (d u) 0 with hu | hu
        · simp only [g, max_eq_right hu, mul_zero, le_refl]
        · exact mul_nonneg hu (le_max_right _ _)
      · have hd : 0 < d t := sub_pos.mpr ht
        exact ⟨t, ht', mul_pos hd (hd.trans_le (le_max_left _ _))⟩
    have hid := pairing hq hm hx hy hf
    rw [he] at hid
    exact (not_lt_of_ge (hid.le.trans
      (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (sub_nonpos.mpr hsum)))) hpos
  · rintro ⟨hm, h⟩ f hf hder
    obtain ⟨a, b, hab, _, hx, hy⟩ := covering x y 0
    have hm' : Moments q y x := fun j hj => (hm j hj).symm
    have hfact : 0 < (q.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos q)
    apply sub_nonneg.mp
    apply nonneg_of_mul_nonneg_right _ hfact
    rw [← pairing hq hm' hy hx hf]
    exact intervalIntegral.integral_nonneg hab.le fun u _ =>
      mul_nonneg (sub_nonneg.mpr (h u)) (hder u)

/-- It suffices that the penultimate derivative be continuous and nondecreasing.
Translate a primitive and use the order on its differences. -/
theorem HigherOrder.sum_le_of_monotone_deriv {q n : ℕ} {x y : Fin n → ℝ}
    (h : HigherOrder (q + 1) x y) {f : ℝ → ℝ} (hf : ContDiff ℝ q f)
    (hm : Monotone (iteratedDeriv q f)) :
    (∑ i, f (x i)) ≤ ∑ i, f (y i) := by
  obtain ⟨g, hg, he⟩ := primitive_step hf
  let S (w : Fin n → ℝ) (s : ℝ) : ℝ := ∑ i, g (w i + s)
  have hS : Monotone (S y - S x) := by
    intro s t hst
    let F (r z : ℝ) := g (z + r)
    have hF (r : ℝ) : ContDiff ℝ (q + 1 : ℕ) (F r) :=
      hg.comp (contDiff_id.add (contDiff_const (c := r)))
    have hdiff (u : ℝ) : 0 ≤ iteratedDeriv (q + 1) (F t - F s) u := by
      rw [iteratedDeriv_sub (hF t).contDiffAt (hF s).contDiffAt]
      simp only [F, iteratedDeriv_comp_add_const]
      rw [iteratedDeriv_succ' (n := q), he]
      exact sub_nonneg.mpr (hm (add_le_add_left hst u))
    have hh := h (F t - F s) ((hF t).sub (hF s)) hdiff
    simp only [Pi.sub_apply, F, S, Finset.sum_sub_distrib] at hh ⊢
    linarith only [hh]
  have hd (w : Fin n → ℝ) : HasDerivAt (S w) (∑ i, f (w i)) 0 := by
    apply HasDerivAt.fun_sum (A := fun i s => g (w i + s)) (A' := fun i => f (w i))
    intro i _
    apply HasDerivAt.comp_const_add
    rw [add_zero, ← he]
    exact (hg.differentiable (by exact_mod_cast Nat.succ_pos q) (w i)).hasDerivAt
  have h0 := hS.deriv_nonneg (x := 0)
  rw [((hd y).sub (hd x)).deriv] at h0
  exact sub_nonneg.mp h0

/-- The usual class of functions with an everywhere existing nonnegative
highest derivative gives exactly the same order as the `ContDiff` test class. -/
theorem classical_iff {q n : ℕ} (x y : Fin n → ℝ) :
    HigherOrder (q + 1) x y ↔
      ∀ f : ℝ → ℝ, (∀ j < q + 1, Differentiable ℝ (iteratedDeriv j f)) →
        (∀ u, 0 ≤ iteratedDeriv (q + 1) f u) → (∑ i, f (x i)) ≤ ∑ i, f (y i) := by
  constructor
  · intro h f hd hp
    have hf : ContDiff ℝ q f := contDiff_nat_iff_iteratedDeriv.mpr
      ⟨fun j hj => (hd j (Nat.lt_succ_of_le hj)).continuous,
        fun j hj => hd j (Nat.lt_succ_of_lt hj)⟩
    apply h.sum_le_of_monotone_deriv hf
    exact monotone_of_deriv_nonneg (hd _ (Nat.lt_succ_self _))
      (by simpa only [iteratedDeriv_succ (n := q)] using hp)
  · intro h f hf hp
    exact h f (contDiff_nat_iff_iteratedDeriv.mp hf).2 hp

end Brady
end
end

/- 15   Moments -/

section

/-!
# Recovery of the moments along a threshold comparison

Below all entries the threshold sum is a polynomial in the negative
threshold. Its coefficients determine exactly the moments up to degree q.
-/

noncomputable section
namespace Brady
open Polynomial

variable {n q : ℕ}

private def powerPolynomial (q : ℕ) (x : Fin n → ℝ) : ℝ[X] :=
  ∑ i, (X + C (x i)) ^ q

private lemma powerPolynomial_coeff (q : ℕ) (x : Fin n → ℝ) (j : ℕ) :
    (powerPolynomial q x).coeff j = (∑ i, x i ^ (q-j)) * (q.choose j : ℝ) := by
  simp only [powerPolynomial, Polynomial.finset_sum_coeff, Polynomial.coeff_X_add_C_pow,
    Finset.sum_mul]

private lemma moments_iff_poly {x y : Fin n → ℝ} :
    Moments q x y ↔ powerPolynomial q x = powerPolynomial q y := by
  constructor
  · intro h
    ext j
    rw [powerPolynomial_coeff,powerPolynomial_coeff,h _ (Nat.sub_le _ _)]
  · intro h j hj
    have he := congrArg (fun P : ℝ[X] => P.coeff (q-j)) h
    dsimp only at he
    rw [powerPolynomial_coeff,powerPolynomial_coeff,Nat.sub_sub_self hj] at he
    exact mul_right_cancel₀ (Nat.cast_ne_zero.mpr (Nat.choose_pos (Nat.sub_le q j)).ne') he

private lemma powerPolynomial_eval (q : ℕ) (x : Fin n → ℝ) (t : ℝ)
    (h : ∀ i, -t ≤ x i) :
    Polynomial.eval t (powerPolynomial q x) = Phi q (-t) x := by
  rw [powerPolynomial, Polynomial.eval_finset_sum, Phi]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hinge,max_eq_left (sub_nonneg.mpr (h i))]
  simp [add_comm]

theorem moments_intermediate {n q : ℕ} {x y z : Fin n → ℝ} (hxy : Moments q x y)
    (hxz : HOrder q x z) (hzy : HOrder q z y) :
    Moments q x z ∧ Moments q z y := by
  have he := moments_iff_poly.mp hxy
  obtain ⟨M,hM⟩ := ((Set.finite_range x).union
    ((Set.finite_range y).union (Set.finite_range z))).bddBelow
  have h : powerPolynomial q x = powerPolynomial q z := by
    apply Polynomial.eq_of_infinite_eval_eq
    refine (Set.Ici_infinite (-M)).mono ?_
    intro t ht
    have htM : -t ≤ M := neg_le.mp (show -M ≤ t from ht)
    have hx : ∀ i, -t ≤ x i := fun i => htM.trans (hM (Or.inl ⟨i,rfl⟩))
    have hy : ∀ i, -t ≤ y i := fun i => htM.trans (hM (Or.inr (Or.inl ⟨i,rfl⟩)))
    have hz : ∀ i, -t ≤ z i := fun i => htM.trans (hM (Or.inr (Or.inr ⟨i,rfl⟩)))
    have hp := congrArg (Polynomial.eval t) he
    rw [powerPolynomial_eval q x t hx,powerPolynomial_eval q y t hy] at hp
    change Polynomial.eval t (powerPolynomial q x) = Polynomial.eval t (powerPolynomial q z)
    rw [powerPolynomial_eval q x t hx,powerPolynomial_eval q z t hz]
    exact le_antisymm (hxz _) ((hzy _).trans_eq hp.symm)
  exact ⟨moments_iff_poly.mpr h,moments_iff_poly.mpr (h.symm.trans he)⟩

end Brady
end

#print axioms Brady.moments_intermediate
end

/- 16   Brady -/

section

/-!
# Brady's monotone path conjecture

The last theorem uses descending lists and ordinary derivatives.
The order already forces equality of the lower moments. No separate
assumption on the moment fibre is needed.
-/

noncomputable section
namespace Brady
open Set

variable {n q : ℕ} {a b x : Fin n → ℝ}

theorem higher_intermediate (ha : Monotone a) (hb : Monotone b) (hx : Monotone x)
    (h : HigherOrder (q+1) a b) (hax : Toward (max 1 q) b a x) :
    HigherOrder (q+1) a x ∧ HigherOrder (q+1) x b := by
  by_cases hq : 1 ≤ q
  · rw [max_eq_right hq] at hax
    rw [convex_iff hq] at h
    have hi (t) := hax.2 t
    simp only [uIcc_of_le (h.2 _),mem_Icc] at hi
    have h₁ : HOrder q a x := fun t => (hi t).1
    have h₂ : HOrder q x b := fun t => (hi t).2
    obtain ⟨hm,hm'⟩ := moments_intermediate h.1 h₁ h₂
    exact ⟨(convex_iff hq _ _).mpr ⟨hm,h₁⟩,(convex_iff hq _ _).mpr ⟨hm',h₂⟩⟩
  · have he : q = 0 := by omega
    subst q
    have hi (i) := hax.1 i
    simp only [uIcc_of_le ((first_iff ha hb).mp h _),mem_Icc] at hi
    exact ⟨(first_iff ha hx).mpr fun i => (hi i).1,(first_iff hx hb).mpr fun i => (hi i).2⟩

theorem higher_path (ha : Monotone a) (hb : Monotone b) (h : HigherOrder (q+1) a b) :
    ∃ γ : ℝ → Fin n → ℝ, Continuous γ ∧ γ 0 = a ∧ γ 1 = b ∧
      (∀ t, Monotone (γ t)) ∧ (∀ t, Moments q a (γ t)) ∧
      (∀ s t, s ≤ t → HigherOrder (q+1) (γ s) (γ t)) ∧
      (∀ s t, s ≤ t → ∀ i, γ t i ∈ uIcc (γ s i) (b i)) ∧
      ∀ s ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1, s ≤ t →
        lengthTo (γ t) (γ s) = (t-s)*lengthTo b a := by
  obtain ⟨γ,hγ,h0,h1,hmono,hinit,hstep,hl⟩ :=
    simultaneous_path (le_max_left 1 q) ha hb
  have hi (t) := higher_intermediate ha hb (hmono t) h (hinit t)
  refine ⟨γ,hγ,h0,h1,hmono,?_,?_,fun s t hst => (hstep s t hst).1,hl⟩
  · intro t
    by_cases hq : 1 ≤ q
    · exact ((convex_iff hq _ _).mp (hi t).1).1
    intro j hj
    have he : j = 0 := by omega
    simp [he]
  · intro s t hst
    exact (higher_intermediate (hmono s) hb (hmono t) (hi s).2 (hstep s t hst)).1

private def reverseList (x : Fin n → ℝ) : Fin n → ℝ := fun i => x i.rev

private lemma reverse_sum (f : Fin n → ℝ) : (∑ i : Fin n, f i.rev) = ∑ i, f i :=
  Equiv.sum_comp Fin.revPerm f

private lemma reverse_order (k : ℕ) (x y : Fin n → ℝ) (h : HigherOrder k x y) :
    HigherOrder k (reverseList x) (reverseList y) := by
  intro f hf hd
  exact (reverse_sum fun i => f (x i)).trans_le
    ((h f hf hd).trans_eq (reverse_sum fun i => f (y i)).symm)

private lemma reverse_length (x y : Fin n → ℝ) :
    lengthTo (reverseList x) (reverseList y) = lengthTo x y :=
  reverse_sum fun i => |x i - y i|

/-- Conjecture 6.5 of Brady, with coordinate monotonicity and constant
speed for the sum of the coordinate distances. -/
theorem brady_conjecture {k n : ℕ} (hk : 1 ≤ k) (b a : Fin n → ℝ)
    (hb : Antitone b) (ha : Antitone a)
    (h : ∀ f : ℝ → ℝ, (∀ j < k, Differentiable ℝ (iteratedDeriv j f)) →
      (∀ u, 0 ≤ iteratedDeriv k f u) → (∑ i, f (b i)) ≤ ∑ i, f (a i)) :
    ∃ p : ℝ → Fin n → ℝ, Continuous p ∧ p 0 = b ∧ p 1 = a ∧
      (∀ t, Antitone (p t)) ∧
      (∀ t, ∀ j < k, (∑ i, (p t i)^j) = ∑ i, (b i)^j) ∧
      (∀ s t, s ≤ t → ∀ f : ℝ → ℝ, (∀ j < k, Differentiable ℝ (iteratedDeriv j f)) →
        (∀ u, 0 ≤ iteratedDeriv k f u) → (∑ i, f (p s i)) ≤ ∑ i, f (p t i)) ∧
      (∀ s t, s ≤ t → ∀ i, p t i ∈ uIcc (p s i) (a i)) ∧
      ∀ s ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1, s ≤ t →
        (∑ i, |p t i - p s i|) = (t-s)*(∑ i, |a i - b i|) := by
  obtain _|q := k
  · omega
  have h₁ : Monotone (reverseList b) := fun _ _ hij => hb (Fin.rev_le_rev.mpr hij)
  have h₂ : Monotone (reverseList a) := fun _ _ hij => ha (Fin.rev_le_rev.mpr hij)
  obtain ⟨γ,hγ,h0,h1,hs,hm,ho,hdir,hl⟩ := higher_path h₁ h₂
    (reverse_order _ _ _ ((classical_iff (q:=q) _ _).mpr h))
  refine ⟨fun t => reverseList (γ t),continuous_pi fun i => (continuous_apply i.rev).comp hγ,
    ?_,?_,fun t _ _ hij => hs t (Fin.rev_le_rev.mpr hij),?_,?_,?_,?_⟩
  · ext i
    simp [h0,reverseList]
  · ext i
    simp [h1,reverseList]
  · intro t j hj
    exact (reverse_sum fun i => (γ t i)^j).trans
      (((hm t j (Nat.le_of_lt_succ hj)).symm).trans (reverse_sum fun i => (b i)^j))
  · intro s t hst
    exact (classical_iff _ _).mp (reverse_order _ _ _ (ho s t hst))
  · intro s t hst i
    simpa only [reverseList,Fin.rev_rev] using hdir s t hst i.rev
  · intro s hs' t ht' hst
    change lengthTo (reverseList (γ t)) (reverseList (γ s)) = (t-s)*lengthTo a b
    rw [reverse_length,hl s hs' t ht' hst,reverse_length]

end Brady

#print axioms Brady.higher_path
#print axioms Brady.brady_conjecture
end
end

/- 17   ThresholdDefs -/

section

/-!
# Higher order comparisons of products of linear factors
-/

noncomputable section
namespace Brady.Threshold
open Polynomial Set

variable {n : ℕ}

def rootsPoly (x : Fin n → ℝ) : ℝ[X] := ∏ i, (X - C (x i))

def productPoly (x : Fin n → ℝ) : ℝ[X] := ∏ i, (1 + C (x i) * X)

def speed (x : Fin n → ℝ) (i : Fin n) : ℝ :=
  ((x i)^2 + 10) / (rootsPoly x).derivative.eval (x i)

def spline (k : ℕ) (x : Fin n → ℝ) (t : ℝ) : ℝ :=
  ∑ i, speed x i * hinge (k-1) t (x i)

def six : Fin 6 → ℝ := ![-3,-2,-1,1,2,3]

def radius : ℝ := 31 / 10

def Inside (A B : ℝ) (x : Fin n → ℝ) : Prop := ∀ i, x i ∈ Icc A B

def Signed (k : ℕ) (x y : Fin n → ℝ) : Prop :=
  Moments k x y ∧ ∀ t, (-1:ℝ)^k * Phi k t y ≤ (-1:ℝ)^k * Phi k t x

def Admissible (k n : ℕ) (A B : ℝ) (L : ℝ[X] →ₗ[ℝ] ℝ) : Prop :=
  ∀ z : Fin (n-(k+1)) → ℝ, Inside A B z → 0 ≤ L (X^(k+1) * productPoly z)

def Implication (k n : ℕ) (A B : ℝ) : Prop :=
  ∀ x y : Fin n → ℝ, Inside A B x → Inside A B y → Signed k x y →
    ∀ L : ℝ[X] →ₗ[ℝ] ℝ, Admissible k n A B L → L (productPoly y) ≤ L (productPoly x)

end Brady.Threshold
end
end

/- 18   Separator -/

section

/-!
# A separating functional for every size and interval

On the reciprocal polynomial R(T)=T^n f(-1/T), use the derivative
at the right endpoint after removing the contribution from factors
at the left endpoint. The latter factors preserve the sign of the test.
-/

noncomputable section
open Polynomial Set
namespace Brady.Threshold

variable {n k : ℕ} {A B : ℝ}

def reciprocal (n : ℕ) : ℝ[X] →ₗ[ℝ] ℝ[X] where
  toFun P := reflect n (P.comp (-X))
  map_add' P Q := by rw [add_comp,reflect_add]
  map_smul' r P := by
    simp only [RingHom.id_apply,smul_eq_C_mul,mul_comp,C_comp,reflect_C_mul]

lemma reciprocal_mul {p q : ℕ} {P Q : ℝ[X]}
    (hp : (P.comp (-X)).natDegree ≤ p) (hq : (Q.comp (-X)).natDegree ≤ q) :
    reciprocal (p+q) (P*Q) = reciprocal p P * reciprocal q Q := by
  change reflect _ ((P*Q).comp (-X)) = _
  rw [mul_comp,reflect_mul _ _ hp hq]
  rfl

lemma reciprocal_product (x : Fin n → ℝ) :
    reciprocal n (productPoly x) = rootsPoly x ∧ ((productPoly x).comp (-X)).natDegree ≤ n := by
  induction n with
  | zero =>
    simp [productPoly,rootsPoly,reciprocal,reflect_one]
  | succ n ih =>
    let z : Fin n → ℝ := fun i => x i.castSucc
    let a := x (Fin.last n)
    let P := 1 + C a * X
    have hx : productPoly x = productPoly z * P := by
      unfold productPoly
      rw [Fin.prod_univ_castSucc]
    have hr : rootsPoly x = rootsPoly z * (X - C a) := by
      unfold rootsPoly
      rw [Fin.prod_univ_castSucc]
    have he : P.comp (-X) = 1 - C a * X := by
      unfold P
      rw [add_comp,one_comp,mul_comp,C_comp,X_comp,mul_neg,sub_eq_add_neg]
    have hd : (P.comp (-X)).natDegree ≤ 1 := by
      rw [he]
      exact (natDegree_sub_le _ _).trans (max_le (by simp)
        ((natDegree_C_mul_le _ _).trans (by simp)))
    have hp : reciprocal 1 P = X-C a := by
      change reflect _ (P.comp (-X)) = _
      rw [he,reflect_sub,reflect_one,reflect_C_mul,reflect_one_X,mul_one,pow_one]
    rw [hx,hr,reciprocal_mul (ih z).2 hd,(ih z).1,hp,mul_comp]
    exact ⟨rfl,(natDegree_mul_le).trans (Nat.add_le_add (ih z).2 hd)⟩

lemma reciprocal_basis (p : ℕ) (z : Fin n → ℝ) :
    reciprocal (p+n) (X^p * productPoly z) = C ((-1:ℝ)^p) * rootsPoly z := by
  have he : ((X:ℝ[X])^p).comp (-X) = C ((-1:ℝ)^p) * X^p := by
    rw [pow_comp,X_comp,map_pow,map_neg,map_one,← mul_pow,neg_one_mul]
  have hd : (((X:ℝ[X])^p).comp (-X)).natDegree ≤ p := by
    rw [he]
    exact (natDegree_C_mul_le _ _).trans (by simp)
  rw [reciprocal_mul hd (reciprocal_product z).2,(reciprocal_product z).1]
  change reflect p (((X:ℝ[X])^p).comp (-X)) * _ = _
  rw [he,reflect_C_mul,reflect_monomial,revAt_le (le_refl p),Nat.sub_self,pow_zero,mul_one]

def endpoint (n : ℕ) (A B : ℝ) : ℝ[X] →ₗ[ℝ] ℝ where
  toFun P := (B-A)*P.derivative.eval B - n * P.eval B
  map_add' P Q := by rw [map_add,eval_add,eval_add]; ring
  map_smul' r P := by
    simp only [RingHom.id_apply,smul_eq_C_mul,derivative_C_mul,eval_mul,eval_C,smul_eq_mul]
    ring

lemma endpoint_mul (P : ℝ[X]) (z : ℝ) :
    endpoint (n+1) A B (P * (X-C z)) =
      (B-z)*endpoint n A B P + (z-A)*P.eval B := by
  simp only [endpoint,LinearMap.coe_mk,AddHom.coe_mk,derivative_mul,derivative_X_sub_C,
    mul_one,eval_add,eval_mul,eval_sub,eval_X,eval_C,Nat.cast_add,Nat.cast_one]
  ring

lemma endpoint_nonneg (z : Fin n → ℝ) (hz : Inside A B z) :
    0 ≤ endpoint n A B (rootsPoly z) ∧ 0 ≤ (rootsPoly z).eval B := by
  induction n with
  | zero =>
    simp [endpoint,rootsPoly]
  | succ n ih =>
    let x : Fin n → ℝ := fun i => z i.castSucc
    let a := z (Fin.last n)
    obtain ⟨h₁,h₂⟩ := ih x (fun i => hz _)
    have h : rootsPoly z = rootsPoly x * (X-C a) := by
      unfold rootsPoly
      rw [Fin.prod_univ_castSucc]
    have h₃ : 0 ≤ B-a := sub_nonneg.mpr (hz _).2
    have h₄ : 0 ≤ a-A := sub_nonneg.mpr (hz _).1
    rw [h,endpoint_mul,eval_mul,eval_sub,eval_X,eval_C]
    exact ⟨add_nonneg (mul_nonneg h₃ h₁) (mul_nonneg h₄ h₂),mul_nonneg h₂ h₃⟩

def separator (k n : ℕ) (A B : ℝ) : ℝ[X] →ₗ[ℝ] ℝ :=
  (-1:ℝ)^(k+1) • (endpoint (n-(k+1)) A B).comp (reciprocal n)

lemma separator_admissible (hn : k+1 ≤ n) (A B : ℝ) :
    Admissible k n A B (separator k n A B) := by
  intro z hz
  have e := reciprocal_basis (k+1) z
  rw [Nat.add_sub_of_le hn] at e
  rw [separator,LinearMap.smul_apply,LinearMap.comp_apply,e,C_mul',map_smul,
    smul_eq_mul,smul_eq_mul,← mul_assoc,← sq,← pow_mul,Nat.mul_comm,pow_mul,
    neg_one_sq,one_pow,one_mul]
  exact (endpoint_nonneg z hz).1

def Reversal (k n : ℕ) (A B : ℝ) : Prop :=
  ∃ x y : Fin n → ℝ, Inside A B x ∧ Inside A B y ∧ Signed k x y ∧
    (-1:ℝ)^(k+1) * endpoint (n-(k+1)) A B (rootsPoly x - rootsPoly y) < 0

lemma Reversal.fails (h : Reversal k n A B) (hn : k+1 ≤ n) :
    ¬Implication k n A B := by
  obtain ⟨x,y,hx,hy,hs,hneg⟩ := h
  intro hh
  have hf := sub_nonneg.mpr (hh x y hx hy hs _ (separator_admissible hn A B))
  rw [← map_sub,separator,LinearMap.smul_apply,LinearMap.comp_apply,map_sub (reciprocal n),
    (reciprocal_product x).1,(reciprocal_product y).1,smul_eq_mul] at hf
  exact hneg.not_ge hf


def padded (x : Fin n → ℝ) (a : ℝ) : Fin (n+1) → ℝ :=
  Fin.snoc (α:=fun _ => ℝ) x a

lemma Inside.pad {x : Fin n → ℝ} (h : Inside A B x) (hab : A ≤ B) :
    Inside A B (padded x A) := by
  intro i
  cases i using Fin.lastCases with
  | last => simpa [padded] using hab
  | cast j => simpa [padded] using h j

lemma Signed.pad {x y : Fin n → ℝ} (h : Signed k x y) (a : ℝ) :
    Signed k (padded x a) (padded y a) := by
  constructor
  · intro j hj
    rw [Fin.sum_univ_castSucc,Fin.sum_univ_castSucc (fun i => padded y a i ^ j)]
    simp only [padded,Fin.snoc_castSucc,Fin.snoc_last,h.1 j hj]
  · intro t
    have he (z : Fin n → ℝ) : Phi k t (padded z a) = Phi k t z + hinge k t a := by
      rw [Phi,Fin.sum_univ_castSucc]
      simp only [padded,Fin.snoc_castSucc,Fin.snoc_last,Phi]
    rw [he,he,mul_add,mul_add]
    exact add_le_add (h.2 t) le_rfl

lemma roots_pad (x : Fin n → ℝ) (a : ℝ) :
    rootsPoly (padded x a) = rootsPoly x * (X-C a) := by
  rw [rootsPoly,Fin.prod_univ_castSucc]
  simp only [padded,Fin.snoc_castSucc,Fin.snoc_last,rootsPoly]

lemma Reversal.pad (h : Reversal k n A B) (hn : k+1 ≤ n) (hab : A < B) :
    Reversal k (n+1) A B := by
  obtain ⟨x,y,hx,hy,hs,hneg⟩ := h
  refine ⟨padded x A,padded y A,hx.pad hab.le,hy.pad hab.le,hs.pad _,?_⟩
  rw [show n+1-(k+1)=(n-(k+1))+1 by omega,roots_pad,roots_pad,← sub_mul,endpoint_mul,
    sub_self,zero_mul,add_zero,mul_left_comm]
  exact mul_neg_of_pos_of_neg (sub_pos.mpr hab) hneg

end Brady.Threshold

#print axioms Brady.Threshold.separator_admissible
#print axioms Brady.Threshold.Reversal.pad
end
end

/- 19   Rescale -/

section

/-!
# Transferring the failure of domination to an arbitrary interval
-/

noncomputable section
namespace Brady.Threshold
open Polynomial Set

variable {n k : ℕ} {x y : Fin n → ℝ} {A B a b : ℝ}

def rescale (a b : ℝ) (x : Fin n → ℝ) := fun i => b * x i + a

lemma Inside.rescale {r : ℝ} (h : Inside (-r) r x) (hb : 0 < b)
    (hl : A = a-b*r) (hr : B = a+b*r) :
    Inside A B (Threshold.rescale a b x) := by
  intro i
  unfold Threshold.rescale
  rw [hl,hr]
  constructor
  · linarith [mul_le_mul_of_nonneg_left (h i).1 hb.le]
  · linarith [mul_le_mul_of_nonneg_left (h i).2 hb.le]

lemma rescaled_phi (k : ℕ) (a t : ℝ) (hb : 0 < b) (x : Fin n → ℝ) :
    Phi k t (rescale a b x) = b^k * Phi k ((t-a)/b) x := by
  rw [Phi,Phi,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have he : b * x i + a - t = b * (x i - (t-a)/b) := by
    field_simp
    ring
  unfold hinge rescale
  rw [he,← mul_pow,mul_max_of_nonneg _ _ hb.le,mul_zero]

lemma Signed.rescale (h : Signed k x y) (a : ℝ) (hb : 0 < b) :
    Signed k (Threshold.rescale a b x) (Threshold.rescale a b y) := by
  constructor
  · intro j hj
    unfold Threshold.rescale
    simp only [add_pow,mul_pow]
    rw [Finset.sum_comm,Finset.sum_comm (s:=Finset.univ)]
    refine Finset.sum_congr rfl fun l hl => ?_
    have hl' : l ≤ k := (Nat.le_of_lt_succ (Finset.mem_range.mp hl)).trans hj
    rw [← Finset.sum_mul,← Finset.sum_mul,← Finset.mul_sum,h.1 l hl',
      ← Finset.sum_mul,← Finset.sum_mul,← Finset.mul_sum]
  · intro t
    rw [rescaled_phi _ _ _ hb,rescaled_phi _ _ _ hb,mul_left_comm,
      mul_left_comm ((-1:ℝ)^k)]
    exact mul_le_mul_of_nonneg_left (h.2 _) (by positivity)

lemma rescaled_roots (x : Fin n → ℝ) (a : ℝ) (hb : 0 < b) (T : ℝ) :
    (rootsPoly (rescale a b x)).eval T = b^n * (rootsPoly x).eval ((T-a)/b) := by
  simp only [rootsPoly,eval_prod,eval_sub,eval_X,eval_C,rescale]
  rw [show b^n = ∏ _ : Fin n, b by simp,← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  field_simp
  ring

lemma rescaled_negative {x y : Fin (k+3) → ℝ} {s : ℝ} (hs : 0 < s)
    (hp : rootsPoly x - rootsPoly y = C (((-1:ℝ)^(k+1))*s) * (X^2+C 10))
    (hb : 0 < b) (hl : A = a-b*radius) (hr : B = a+b*radius) :
    (-1:ℝ)^(k+1) * endpoint 2 A B
      (rootsPoly (rescale a b x) - rootsPoly (rescale a b y)) < 0 := by
  let R := rootsPoly (rescale a b x) - rootsPoly (rescale a b y)
  let v := b^(k+3) * (((-1:ℝ)^(k+1))*s)
  have he (t : ℝ) : R.eval t = v * (((t-a)/b)^2+10) := by
    unfold R v
    rw [eval_sub,rescaled_roots _ _ hb,rescaled_roots _ _ hb,← mul_sub,← eval_sub,hp]
    simp only [eval_mul,eval_add,eval_X,eval_C,eval_pow]
    ring
  have hz : (B-a)/b = radius := by rw [hr,add_sub_cancel_left,mul_div_cancel_left₀ _ hb.ne']
  have hd : R.derivative.eval B = v * (2 * radius * (1/b)) := by
    have hder := (R.hasDerivAt B)
    have heq : (fun t => R.eval t) = fun t => v * (((t-a)/b)^2+10) := funext he
    rw [heq] at hder
    have hder' := (((((hasDerivAt_id' B).sub_const a).div_const b).pow 2).add_const
      (10:ℝ)).const_mul v
    simpa only [hz,Nat.cast_ofNat,Nat.reduceSub,pow_one] using hder.unique hder'
  have hval : R.eval B = v * (radius^2+10) := by rw [he,hz]
  change (-1:ℝ)^(k+1) * ((B-A)*R.derivative.eval B - (2:ℕ) * R.eval B) < 0
  have hp' : ((-1:ℝ)^(k+1))^2 = 1 := by
    rw [← pow_mul,Nat.mul_comm,pow_mul,neg_one_sq,one_pow]
  rw [hd,hval,hl,hr]
  have heq : (-1:ℝ)^(k+1) *
      ((a+b*radius-(a-b*radius))*(v*(2*radius*(1/b))) - (2:ℕ)*(v*(radius^2+10))) =
      ((-1:ℝ)^(k+1))^2 * b^(k+3) * s * (2*(radius^2-10)) := by
    unfold v
    push_cast
    field_simp
    ring
  rw [heq,hp']
  exact mul_neg_of_pos_of_neg (by positivity) (by norm_num [radius])

theorem transfer {k : ℕ} (hab : A < B)
    (h : ∃ (x y : Fin (k+3) → ℝ) (s : ℝ), 0 < s ∧ Inside (-radius) radius x ∧
      Inside (-radius) radius y ∧ Signed k x y ∧
      rootsPoly x - rootsPoly y = C (((-1:ℝ)^(k+1))*s) * (X^2+C 10)) :
    Reversal k (k+3) A B := by
  obtain ⟨x,y,s,hs,hx,hy,hsign,hpoly⟩ := h
  let a := (A+B)/2
  let b := (B-A)/(2*radius)
  have hb : 0 < b := div_pos (sub_pos.mpr hab) (by norm_num [radius])
  have hl : A = a-b*radius := by unfold a b radius; ring
  have hr : B = a+b*radius := by unfold a b radius; ring
  refine ⟨_,_,hx.rescale hb hl hr,hy.rescale hb hl hr,hsign.rescale _ hb,?_⟩
  rw [show k+3-(k+1)=2 by omega]
  exact rescaled_negative hs hpoly hb hl hr

end Brady.Threshold

#print axioms Brady.Threshold.transfer
end
end

/- 20   PerturbBase -/

section

/-!
# A configuration extending the six prescribed nodes

Extra nodes lie strictly between zero and one. The first six coordinates
are therefore separated from each of them.
-/

noncomputable section
open Set
namespace Brady.Threshold
namespace Perturb

lemma six_injective : Function.Injective six := by
  intro i j
  fin_cases i <;> fin_cases j <;> norm_num [six]

lemma six_location (i : Fin 6) :
    six i ∈ Ioo (-radius) radius ∧ six i ∉ Ioo (0:ℝ) 1 := by
  fin_cases i <;> norm_num [six,mem_Ioo,radius]

def extra {n : ℕ} (i : Fin n) : ℝ := ((i.val : ℝ)+1) / ((n:ℝ)+1)

lemma extra_mono {n : ℕ} : StrictMono (extra (n := n)) := by
  intro i j h
  exact div_lt_div_of_pos_right
    (add_lt_add_right (Nat.cast_lt.mpr (show i.val < j.val from h)) _) (by positivity)

lemma extra_mem {n : ℕ} (i : Fin n) : extra i ∈ Ioo (0:ℝ) 1 := by
  unfold extra
  exact ⟨by positivity,(div_lt_one (by positivity)).mpr
    (add_lt_add_right (Nat.cast_lt.mpr i.isLt) _)⟩

def nodes {n : ℕ} (i : Fin n) : ℝ :=
  if h : i.val < 6 then six ⟨i.val,h⟩ else extra i

lemma nodes_injective {n : ℕ} : Function.Injective (nodes (n := n)) := by
  intro i j h
  unfold nodes at h
  split at h <;> split at h
  · exact Fin.ext (congrArg (@Fin.val 6) (six_injective h))
  · exact False.elim ((six_location _).2 (h.symm ▸ extra_mem j))
  · exact False.elim ((six_location _).2 (h ▸ extra_mem i))
  exact extra_mono.injective h

lemma nodes_inside {n : ℕ} (i : Fin n) : nodes i ∈ Ioo (-radius) radius := by
  unfold nodes
  split
  · exact (six_location _).1
  obtain ⟨h0,h1⟩ := extra_mem i
  exact ⟨lt_trans (by norm_num [radius]) h0,lt_trans h1 (by norm_num [radius])⟩

end Perturb

theorem base_nodes {k : ℕ} (hk : 3 ≤ k) :
    ∃ z : Fin (k+3) → ℝ, Function.Injective z ∧
      (∀ i : Fin 6, z (Fin.castLE (by omega : 6 ≤ k+3) i) = six i) ∧
      ∀ i, z i ∈ Set.Ioo (-radius) radius := by
  refine ⟨Perturb.nodes,Perturb.nodes_injective,?_,Perturb.nodes_inside⟩
  intro i
  rw [Perturb.nodes,dif_pos (show (Fin.castLE (by omega : 6 ≤ k+3) i).val < 6 from i.isLt)]
  exact congrArg six (Fin.ext rfl)

end Brady.Threshold
end
end

/- 21   PerturbPolynomial -/

section

/-!
# The polynomial encoded by distinct inverse branches

The equation for a branch is a level set of a rational function with
strictly positive denominator. Subtracting a fixed level changes only
the low-degree terms in its numerator.
-/

noncomputable section
open Polynomial
namespace Brady.Threshold.Perturb

variable {n k : ℕ} {z x : Fin n → ℝ}

lemma roots_monic (z : Fin n → ℝ) : (rootsPoly z).Monic :=
  monic_prod_X_sub_C z _

lemma roots_degree (z : Fin n → ℝ) : (rootsPoly z).natDegree = n := by
  rw [rootsPoly,natDegree_finset_prod_X_sub_C_eq_card,Finset.card_univ,Fintype.card_fin]

lemma roots_zero (z : Fin n → ℝ) (i : Fin n) : (rootsPoly z).eval (z i) = 0 := by
  rw [rootsPoly,eval_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [eval_sub,eval_X,eval_C,sub_self])

lemma roots_derivative (z : Fin n → ℝ) (i : Fin n) :
    (rootsPoly z).derivative.eval (z i) = ∏ j ∈ Finset.univ.erase i, (z i - z j) := by
  rw [rootsPoly,← Finset.mul_prod_erase _ (fun j => X - C (z j)) (Finset.mem_univ i),
    derivative_mul,derivative_X_sub_C,one_mul,eval_add,eval_mul,eval_sub,eval_X,eval_C,
    sub_self,zero_mul,add_zero,eval_prod]
  simp only [eval_sub,eval_X,eval_C]

lemma roots_simple (hz : Function.Injective z) (i : Fin n) :
    (rootsPoly z).derivative.eval (z i) ≠ 0 := by
  rw [roots_derivative]
  exact Finset.prod_ne_zero_iff.mpr fun j hj => sub_ne_zero.mpr fun h =>
    (Finset.mem_erase.mp hj).1 (hz h.symm)

def denominator : ℝ[X] := X^2 + C 10

lemma denominator_eval (t : ℝ) : denominator.eval t = t^2+10 := by
  rw [denominator,eval_add,eval_pow,eval_X,eval_C]

lemma denominator_ne (t : ℝ) : denominator.eval t ≠ 0 := by
  rw [denominator_eval]
  positivity

def level (k : ℕ) (z : Fin n → ℝ) (t : ℝ) : ℝ :=
  (-1:ℝ)^k * ((rootsPoly z).eval t / denominator.eval t)

lemma sign_sq (k : ℕ) : (-1:ℝ)^k * (-1:ℝ)^k = 1 := by
  rw [← mul_pow,neg_mul_neg,one_mul,one_pow]

lemma level_zero (k : ℕ) (z : Fin n → ℝ) (i : Fin n) : level k z (z i) = 0 := by
  rw [level,roots_zero,zero_div,mul_zero]

lemma level_root {t s : ℝ} (h : level k z t = s) :
    (rootsPoly z + C (((-1:ℝ)^(k+1))*s) * denominator).eval t = 0 := by
  have he : (rootsPoly z).eval t / denominator.eval t = (-1:ℝ)^k * s := by
    rw [← h,level,← mul_assoc,sign_sq,one_mul]
  rw [eval_add,eval_mul,eval_C,(div_eq_iff (denominator_ne t)).mp he,
    pow_succ,mul_neg_one,neg_mul,neg_mul,add_neg_cancel]

lemma level_polynomial (hn : 2 < n) (hx : Function.Injective x) {s : ℝ}
    (h : ∀ i, level k z (x i) = s) :
    rootsPoly x = rootsPoly z + C (((-1:ℝ)^(k+1))*s) * denominator := by
  have hd : (C (((-1:ℝ)^(k+1))*s) * denominator).degree < (rootsPoly z).degree := by
    apply degree_lt_degree
    apply lt_of_le_of_lt (natDegree_C_mul_le _ _)
    rw [denominator,natDegree_add_C,natDegree_X_pow,roots_degree]
    exact hn
  apply eq_of_degree_le_of_eval_index_eq Finset.univ hx.injOn
  · rw [degree_eq_natDegree (roots_monic x).ne_zero,roots_degree,Finset.card_univ,
      Fintype.card_fin]
  · rw [degree_add_eq_left_of_degree_lt hd,degree_eq_natDegree (roots_monic x).ne_zero,
      degree_eq_natDegree (roots_monic z).ne_zero,roots_degree,roots_degree]
  · exact (roots_monic x).trans ((roots_monic z).add_of_left hd).symm
  intro i _
  rw [roots_zero,level_root (h i)]

lemma level_shift {s : ℝ}
    (he : rootsPoly x = rootsPoly z + C (((-1:ℝ)^(k+1))*s) * denominator) :
    level k z = fun t => s + level k x t := by
  funext t
  rw [level,level,he,eval_add,eval_mul,eval_C,add_div,
    mul_div_cancel_right₀ _ (denominator_ne t),mul_add,pow_succ,mul_neg_one,
    neg_mul,mul_neg,← mul_assoc,sign_sq,one_mul]
  ring

end Brady.Threshold.Perturb
end
end

/- 22   Perturb -/

section

/-!
# A differentiable path of simple real roots

Each initial root supplies a local inverse of the level function. The
finitely many inverse branches remain distinct on a common neighborhood.
Their defining level equation recovers the polynomial, and shifting the
level gives the derivative at every nearby parameter.
-/

noncomputable section
open Polynomial Filter
open scoped Topology
namespace Brady.Threshold
namespace Perturb

variable {n k : ℕ} {z : Fin n → ℝ}

def levelSlope (k : ℕ) (z : Fin n → ℝ) (i : Fin n) : ℝ :=
  (-1:ℝ)^k * ((rootsPoly z).derivative.eval (z i) / denominator.eval (z i))

lemma slope_ne (k : ℕ) (hz : Function.Injective z) (i : Fin n) : levelSlope k z i ≠ 0 :=
  mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
    (div_ne_zero (roots_simple hz i) (denominator_ne _))

lemma slope_inv (k : ℕ) (z : Fin n → ℝ) (i : Fin n) :
    (levelSlope k z i)⁻¹ = (-1:ℝ)^k * speed z i := by
  rw [levelSlope,mul_inv,← inv_pow,inv_neg_one,inv_div,denominator_eval,speed]

lemma level_derivative (k : ℕ) (z : Fin n → ℝ) (i : Fin n) :
    HasStrictDerivAt (level k z) (levelSlope k z i) (z i) := by
  have h := (((rootsPoly z).hasStrictDerivAt (z i)).fun_div
    (denominator.hasStrictDerivAt (z i)) (denominator_ne _)).const_mul ((-1:ℝ)^k)
  rw [roots_zero,zero_mul,sub_zero,pow_two,mul_div_mul_right _ _ (denominator_ne _)] at h
  exact h

lemma branch (k : ℕ) (hz : Function.Injective z) (i : Fin n) :
    ∃ g : ℝ → ℝ, g 0 = z i ∧ ∀ᶠ s in 𝓝 (0:ℝ), ContinuousAt g s ∧
      ∀ᶠ u in 𝓝 s, level k z (g u) = u := by
  have h := (level_derivative k z i).hasStrictFDerivAt_equiv (slope_ne k hz i)
  let e := h.toOpenPartialHomeomorph (level k z)
  have hs : z i ∈ e.source := h.mem_toOpenPartialHomeomorph_source
  have ht : (0:ℝ) ∈ e.target := by
    rw [← level_zero k z i]
    exact e.map_source hs
  refine ⟨e.symm,?_,?_⟩
  · rw [← level_zero k z i]
    exact e.left_inv hs
  filter_upwards [e.open_target.mem_nhds ht] with s hst
  exact ⟨e.continuousAt_symm hst,e.eventually_right_inverse hst⟩

lemma distinct_near {x : ℝ → Fin n → ℝ}
    (hc : ContinuousAt x 0) (hi : Function.Injective (x 0)) :
    ∀ᶠ s in 𝓝 (0:ℝ), Function.Injective (x s) := by
  have he : ∀ᶠ s in 𝓝 (0:ℝ), ∀ i j, i ≠ j → x s i ≠ x s j := by
    apply eventually_all.mpr
    intro i
    apply eventually_all.mpr
    intro j
    by_cases h : i = j
    · exact Eventually.of_forall fun _ h' => False.elim (h' h)
    have hcont := continuousAt_pi.mp hc
    exact ((ContinuousAt.ne_iff_eventually_ne (hcont i) (hcont j)).mp
      (hi.ne h)).mono fun _ hne _ => hne
  filter_upwards [he] with s hs
  exact fun i j h => by_contra fun hij => hs i j hij h

end Perturb

open Perturb in
theorem root_path {k : ℕ} (hk : 3 ≤ k) (z : Fin (k+3) → ℝ) (hz : Function.Injective z) :
    ∃ x : ℝ → Fin (k+3) → ℝ, x 0 = z ∧ ContinuousAt x 0 ∧
      ∀ᶠ s in 𝓝 (0:ℝ),
        rootsPoly (x s) = rootsPoly z + C (((-1:ℝ)^(k+1))*s) * (X^2+C 10) ∧
        ∀ i, HasDerivAt (fun u => x u i) (((-1:ℝ)^k) * speed (x s) i) s := by
  choose g hg0 hg using branch k hz
  let x : ℝ → Fin (k+3) → ℝ := fun s i => g i s
  have h0 : x 0 = z := funext hg0
  have hc : ContinuousAt x 0 := continuousAt_pi.mpr fun i => (hg i).self_of_nhds.1
  have hi := distinct_near hc (show Function.Injective (x 0) by rwa [h0])
  have hn : 2 < k+3 := (lt_of_lt_of_le (by decide : 2 < 3) hk).trans_le (Nat.le_add_right _ _)
  refine ⟨x,h0,hc,?_⟩
  filter_upwards [hi,eventually_all.mpr hg] with s hsi hs
  have he := level_polynomial (x := x s) (z := z) (s := s) (k := k) hn hsi
    (fun i => (hs i).2.self_of_nhds)
  refine ⟨he,?_⟩
  intro i
  have hd : HasStrictDerivAt (level k z) (levelSlope k (x s) i) (x s i) := by
    rw [level_shift he]
    exact (level_derivative k (x s) i).const_add s
  rw [← slope_inv]
  exact HasDerivAt.of_local_left_inverse (hs i).1 hd.hasDerivAt
    (slope_ne k hsi i) (hs i).2

end Brady.Threshold
end
end

/- 23   NodeWeights -/

section

/-!
# Speeds from the leading coefficient of the Lagrange interpolant

At n = k+3 distinct nodes, the functional given by the speeds kills all
polynomials of degree strictly less than k. Multiplication by X² + 10
reduces this to extraction of the coefficient of degree n−1.
-/

noncomputable section
namespace Brady.Threshold
open Polynomial Finset Filter
open scoped Topology

variable {n k : ℕ}
namespace Nodes

lemma eval_node (x : Fin n → ℝ) (i : Fin n) :
    (rootsPoly x).eval (x i) = 0 :=
  Lagrange.eval_nodal_at_node (mem_univ i)

lemma eval_derivative (x : Fin n → ℝ) (i : Fin n) :
    (rootsPoly x).derivative.eval (x i) = ∏ j ∈ univ.erase i, (x i-x j) := by
  change (Lagrange.nodal univ x).derivative.eval (x i) = _
  rw [Lagrange.eval_nodal_derivative_eval_node_eq (mem_univ i),Lagrange.eval_nodal]

lemma derivative_ne {x : Fin n → ℝ} (hx : Function.Injective x) (i : Fin n) :
    (rootsPoly x).derivative.eval (x i) ≠ 0 := by
  rw [eval_derivative]
  exact prod_ne_zero_iff.mpr fun j hj => sub_ne_zero.mpr (hx.ne (mem_erase.mp hj).1.symm)

lemma derivative_cont (i : Fin n) :
    Continuous (fun x : Fin n → ℝ => (rootsPoly x).derivative.eval (x i)) := by
  simp only [eval_derivative]
  fun_prop

lemma speed_cont {x : Fin n → ℝ} (hx : Function.Injective x) (i : Fin n) :
    ContinuousAt (fun y : Fin n → ℝ => speed y i) x :=
  (((continuous_apply i).pow 2).add continuous_const).continuousAt.div
    (derivative_cont i).continuousAt (derivative_ne hx i)

lemma near_injective {x : Fin n → ℝ} (hx : Function.Injective x) :
    ∀ᶠ y in 𝓝 x, Function.Injective y := by
  have h : ∀ᶠ y in 𝓝 x, ∀ i j, i ≠ j → y i ≠ y j := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases hij : i = j
    · exact Eventually.of_forall fun _ h => (h hij).elim
    · have hi : ContinuousAt (fun y : Fin n → ℝ => y i) x := (continuous_apply i).continuousAt
      have hj : ContinuousAt (fun y : Fin n → ℝ => y j) x := (continuous_apply j).continuousAt
      have hn := (hi.ne_iff_eventually_ne hj).mp (hx.ne hij)
      exact hn.mono fun _ h _ => h
  exact h.mono fun _ h _ _ he => Classical.byContradiction fun hn => h _ _ hn he

lemma weighted_top {x : Fin (k+3) → ℝ} (hx : Function.Injective x)
    (Q : ℝ[X]) (hd : Q.natDegree ≤ k+2) :
    (∑ i, Q.eval (x i) / (rootsPoly x).derivative.eval (x i)) = Q.coeff (k+2) := by
  have hdeg : Q.degree < ↑(univ : Finset (Fin (k+3))).card := by
    rw [card_univ,Fintype.card_fin]
    exact lt_of_le_of_lt Polynomial.degree_le_natDegree (WithBot.coe_lt_coe.mpr
      (Nat.lt_succ_of_le hd))
  have h := congrArg (fun p : ℝ[X] => p.coeff (k+2)) (Lagrange.eq_interpolate hx.injOn hdeg)
  dsimp only at h
  rw [Lagrange.interpolate_apply,finset_sum_coeff] at h
  rw [h]
  refine Finset.sum_congr rfl fun i hi => ?_
  have htop : (Lagrange.nodal (univ.erase i) x).coeff (k+2) = 1 := by
    have hm : (Lagrange.nodal (univ.erase i) x).Monic := Lagrange.nodal_monic
    simpa only [Lagrange.natDegree_nodal,card_erase_of_mem hi,card_univ,
      Fintype.card_fin,Nat.add_sub_cancel] using hm.coeff_natDegree
  rw [Lagrange.basis_eq_prod_sub_inv_mul_nodal_div hi,← Lagrange.nodal_erase_eq_nodal_div hi,
    coeff_C_mul,coeff_C_mul,htop,mul_one,Lagrange.nodalWeight_eq_eval_derivative_nodal hi,
    div_eq_mul_inv]
  rfl

end Nodes

theorem annihilate {k : ℕ} {x : Fin (k+3) → ℝ} (hx : Function.Injective x)
    (R : ℝ[X]) (hd : R.natDegree < k) :
    (∑ i, speed x i * R.eval (x i)) = 0 := by
  let Q : ℝ[X] := (X^2 + C 10) * R
  have hQ : Q.natDegree < k+2 := by
    have hp : ((X:ℝ[X])^2 + C 10).natDegree ≤ 2 := natDegree_add_le _ _ |>.trans (by simp)
    refine lt_of_le_of_lt natDegree_mul_le ?_
    omega
  rw [← coeff_eq_zero_of_natDegree_lt hQ,← Nodes.weighted_top hx Q hQ.le]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Q,eval_mul,eval_add,eval_pow,eval_X,eval_C,speed,div_mul_eq_mul_div]

end Brady.Threshold
end
end

/- 24   NodeSupport -/

section

/-!
# Compact support of the splines

Beyond the last node every truncated power vanishes. On the other side
all powers are ordinary polynomials, and Lagrange cancellation applies.
-/

noncomputable section
namespace Brady.Threshold.Nodes
open Polynomial Finset Filter
open scoped Topology

variable {k n : ℕ} {x : Fin (k+3) → ℝ}

lemma cancel (hk : 1 ≤ k) (hx : Function.Injective x) (t : ℝ) :
    (∑ i, speed x i * (x i - t)^(k-1)) = 0 := by
  have hd : ((X-C t)^(k-1)).natDegree < k := by
    rw [natDegree_pow,natDegree_X_sub_C,mul_one]
    omega
  simpa only [eval_pow,eval_sub,eval_X,eval_C] using annihilate hx _ hd

lemma supported_left (hk : 1 ≤ k) (hx : Function.Injective x) {t : ℝ}
    (h : ∀ i, t ≤ x i) : spline k x t = 0 := by
  simp only [spline,hinge,max_eq_left (sub_nonneg.mpr (h _))]
  exact cancel hk hx t

lemma supported_right (hk : 2 ≤ k) {t : ℝ} (h : ∀ i, x i ≤ t) :
    spline k x t = 0 := by
  have hk' : k-1 ≠ 0 := by omega
  simp only [spline,hinge,max_eq_right (sub_nonpos.mpr (h _)),zero_pow hk',mul_zero,
    Finset.sum_const_zero]

lemma spline_cont (k : ℕ) (x : Fin n → ℝ) : Continuous (spline k x) := by
  unfold spline hinge
  fun_prop

lemma joint_cont (k : ℕ) {x : Fin n → ℝ} (hx : Function.Injective x) (t : ℝ) :
    ContinuousAt (fun p : (Fin n → ℝ) × ℝ => spline k p.1 p.2) (x,t) := by
  unfold spline
  unfold ContinuousAt
  refine tendsto_finset_sum _ fun i _ => ?_
  have hc : ContinuousAt (Prod.fst : (Fin n → ℝ) × ℝ → (Fin n → ℝ)) (x,t) := continuousAt_fst
  have h₁ : ContinuousAt (fun p : (Fin n → ℝ) × ℝ => speed p.1 i) (x,t) :=
    (speed_cont hx i).tendsto.comp hc.tendsto
  have h₂ : Continuous (fun p : (Fin n → ℝ) × ℝ => hinge (k-1) p.2 (p.1 i)) := by
    unfold hinge
    fun_prop
  exact h₁.tendsto.mul h₂.continuousAt.tendsto

lemma has_minimum (hk : 2 ≤ k) (hx : Function.Injective x) :
    ∃ t, IsMinOn (spline k x) Set.univ t := by
  obtain ⟨a,ha⟩ := (Set.finite_range x).bddBelow
  obtain ⟨b,hb⟩ := (Set.finite_range x).bddAbove
  have hL (i) : a ≤ x i := ha ⟨i,rfl⟩
  have hR (i) : x i ≤ b := hb ⟨i,rfl⟩
  have hab : a ≤ b := (hL 0).trans (hR 0)
  obtain ⟨t,_,ht⟩ := isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr hab)
    (spline_cont k x).continuousOn
  refine ⟨t,fun u _ => ?_⟩
  have hz : spline k x t ≤ 0 := (ht (Set.left_mem_Icc.mpr hab)).trans_eq
    (supported_left (by omega) hx hL)
  rcases le_total u a with h|h
  · exact hz.trans_eq (supported_left (by omega) hx (fun i => h.trans (hL i))).symm
  rcases le_total u b with h'|h'
  · exact ht ⟨h,h'⟩
  · exact hz.trans_eq (supported_right hk (fun i => (hR i).trans h')).symm

end Brady.Threshold.Nodes
end
end

/- 25   NodeLift -/

section

/-!
# Inserting one more node

Removing the last node gives a lower order spline. At a minimum of the
new spline the derivative vanishes, and the value agrees with that of
the lower order spline. The new node can occur anywhere on the real line.
-/

noncomputable section
namespace Brady.Threshold.Nodes
open Polynomial Finset Set Filter
open scoped Topology

variable {n k : ℕ}

def drop (x : Fin (n+1) → ℝ) : Fin n → ℝ := fun i => x i.castSucc

lemma drop_cont (n : ℕ) :
    Continuous (drop : (Fin (n+1) → ℝ) → (Fin n → ℝ)) := by
  unfold drop
  fun_prop

lemma drop_poly (x : Fin (n+1) → ℝ) :
    rootsPoly x = rootsPoly (drop x) * (X-C (x (Fin.last n))) :=
  Fin.prod_univ_castSucc (fun i => X-C (x i))

lemma drop_derivative (x : Fin (n+1) → ℝ) (i : Fin n) :
    (rootsPoly x).derivative.eval (x i.castSucc) =
      (rootsPoly (drop x)).derivative.eval (drop x i) * (x i.castSucc - x (Fin.last n)) := by
  have h : (rootsPoly (drop x)).eval (x i.castSucc) = 0 := eval_node (drop x) i
  rw [drop_poly,derivative_mul,eval_add,eval_mul,eval_mul,eval_sub,eval_X,eval_C,
    h,zero_mul,add_zero]
  rfl

lemma speed_drop {x : Fin (n+1) → ℝ} (hx : Function.Injective x) (i : Fin n) :
    speed x i.castSucc * (x i.castSucc - x (Fin.last n)) = speed (drop x) i := by
  have hn : x i.castSucc - x (Fin.last n) ≠ 0 :=
    sub_ne_zero.mpr (hx.ne (Fin.castSucc_ne_last i))
  rw [speed,speed,drop_derivative,← div_div,div_mul_cancel₀ _ hn]
  rfl

lemma hinge_step (hk : 2 ≤ k) (x t : ℝ) :
    hinge k t x = (x-t) * hinge (k-1) t x := by
  rcases le_total t x with h|h
  · rw [hinge,hinge,max_eq_left (sub_nonneg.mpr h),← pow_succ',
      Nat.sub_add_cancel (by omega : 1 ≤ k)]
  · rw [hinge,hinge,max_eq_right (sub_nonpos.mpr h),zero_pow (by omega : k ≠ 0),
      zero_pow (by omega : k-1 ≠ 0),mul_zero]

lemma recurrence (hk : 2 ≤ k) {x : Fin (n+1) → ℝ} (hx : Function.Injective x) (t : ℝ) :
    spline k (drop x) t = spline (k+1) x t + (t - x (Fin.last n)) * spline k x t := by
  have h (i : Fin (n+1)) :
      speed x i * hinge k t (x i) + (t - x (Fin.last n)) * (speed x i * hinge (k-1) t (x i)) =
        speed x i * (x i - x (Fin.last n)) * hinge (k-1) t (x i) := by
    rw [hinge_step hk]
    ring
  simp only [spline,Nat.add_sub_cancel,Finset.mul_sum,← Finset.sum_add_distrib,h]
  conv_rhs => rw [Fin.sum_univ_castSucc]
  simp only [speed_drop hx,sub_self,mul_zero,zero_mul,add_zero]
  rfl

lemma hinge_deriv (hk : 2 ≤ k) (z t : ℝ) :
    HasDerivAt (fun s => hinge k s z) (-(k:ℝ) * hinge (k-1) t z) t := by
  have hp (s : ℝ) : HasDerivAt (fun u : ℝ => (z-u)^k) (-(k:ℝ)*(z-s)^(k-1)) s := by
    simpa only [mul_neg_one,neg_mul] using ((hasDerivAt_id' s).const_sub z).pow k
  have lo (u : ℝ) (hu : u ≤ z) : hinge k u z = (z-u)^k := by
    rw [hinge,max_eq_left (sub_nonneg.mpr hu)]
  have hi (u : ℝ) (hu : z ≤ u) : hinge k u z = 0 := by
    rw [hinge,max_eq_right (sub_nonpos.mpr hu),zero_pow (by omega : k ≠ 0)]
  rcases lt_trichotomy t z with h|rfl|h
  · unfold hinge
    rw [max_eq_left (sub_nonneg.mpr h.le)]
    apply (hp t).congr_of_eventuallyEq
    filter_upwards [eventually_le_nhds h] with u hu
    exact lo u hu
  · have h₁ : HasDerivWithinAt (fun s => hinge k s t) 0 (Iic t) t := by
      have hp' := hp t
      rw [sub_self,zero_pow (by omega : k-1 ≠ 0),mul_zero] at hp'
      exact hp'.hasDerivWithinAt.congr (fun u hu => lo u hu) (lo _ le_rfl)
    have h₂ : HasDerivWithinAt (fun s => hinge k s t) 0 (Ici t) t :=
      (hasDerivWithinAt_const _ _ (0:ℝ)).congr (fun u hu => hi u hu) (hi _ le_rfl)
    unfold hinge
    rw [sub_self,max_self,zero_pow (by omega : k-1 ≠ 0),mul_zero]
    simpa only [Iic_union_Ici,hasDerivWithinAt_univ] using h₁.union h₂
  · unfold hinge
    rw [max_eq_right (sub_nonpos.mpr h.le),
      zero_pow (by omega : k-1 ≠ 0),mul_zero]
    apply (hasDerivAt_const t (0:ℝ)).congr_of_eventuallyEq
    filter_upwards [eventually_ge_nhds h] with u hu
    exact hi u hu

lemma spline_deriv (hk : 2 ≤ k) (x : Fin n → ℝ) (t : ℝ) :
    HasDerivAt (spline (k+1) x) (-(k:ℝ) * spline k x t) t := by
  simp only [spline,Finset.mul_sum]
  refine HasDerivAt.fun_sum fun i _ => ?_
  rw [mul_left_comm]
  exact (hinge_deriv hk (x i) t).const_mul (speed x i)

lemma lift (hk : 2 ≤ k) {x : Fin (k+1+3) → ℝ} (hx : Function.Injective x)
    (h : ∀ t, 0 ≤ spline k (drop x) t) : ∀ t, 0 ≤ spline (k+1) x t := by
  obtain ⟨a,ha⟩ := has_minimum (by omega : 2 ≤ k+1) hx
  have hd := (ha.isLocalMin univ_mem).hasDerivAt_eq_zero (spline_deriv hk x a)
  have hz := (mul_eq_zero.mp hd).resolve_left
    (neg_ne_zero.mpr (Nat.cast_ne_zero.mpr (by omega : k ≠ 0)))
  have h₀ := h a
  rw [recurrence hk hx,hz,mul_zero,add_zero] at h₀
  exact fun t => h₀.trans (ha (Set.mem_univ t))

end Brady.Threshold.Nodes
end
end

/- 26   LiftCore -/

section

/-!
# Integrating the tangent inequalities along the root path

The speeds annihilate powers of degree below `k`. Thus the first `k`
moments are constant and every signed truncated-power sum is increasing
on any segment of the path where its spline is nonnegative.
-/

noncomputable section
open Set Filter Polynomial
open scoped Topology
namespace Brady.Threshold.Lift

variable {k : ℕ} {x : ℝ → Fin (k+3) → ℝ} {s : ℝ}

def Velocity (x : ℝ → Fin (k+3) → ℝ) (s : ℝ) : Prop :=
  ∀ i, HasDerivAt (fun u => x u i) (((-1:ℝ)^k) * speed (x s) i) s

lemma moment_deriv (hk : 3 ≤ k) (hv : Velocity x s) (hi : Function.Injective (x s))
    {j : ℕ} (hj : j ≤ k) : HasDerivAt (fun u => ∑ i, x u i ^ j) 0 s := by
  have he := annihilate hi ((X:ℝ[X])^(j-1)) (by rw [natDegree_X_pow]; omega)
  simp only [eval_pow,eval_X] at he
  have hd (i : Fin (k+3)) : HasDerivAt (fun u => x u i ^ j)
      (((j:ℝ) * (-1:ℝ)^k) * (speed (x s) i * x s i ^ (j-1))) s := by
    convert (hv i).pow j using 1
    ring
  have h := HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => hd i)
  rw [← Finset.mul_sum,he,mul_zero] at h
  exact h

lemma hinge_deriv (hk : 3 ≤ k) (hv : Velocity x s) (i : Fin (k+3)) (t : ℝ) :
    HasDerivAt (fun u => hinge k t (x u i))
      (((-1:ℝ)^k * (k:ℝ)) * (speed (x s) i * hinge (k-1) t (x s i))) s := by
  have hflip (j : ℕ) (z : ℝ) : hinge j (-z) (-t) = hinge j t z := by
    rw [hinge,hinge,neg_sub_neg]
  have h := (Nodes.hinge_deriv (k := k) (by omega) (-t) (-(x s i))).comp s (hv i).neg
  simp only [Function.comp_def,Pi.neg_apply,hflip] at h
  convert h using 1
  ring

lemma phi_deriv (hk : 3 ≤ k) (hv : Velocity x s) (t : ℝ) :
    HasDerivAt (fun u => (-1:ℝ)^k * Phi k t (x u)) ((k:ℝ) * spline k (x s) t) s := by
  have hd := HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => hinge_deriv hk hv i t)
  rw [← Finset.mul_sum] at hd
  have h := hd.const_mul ((-1:ℝ)^k)
  rw [← mul_assoc,← mul_assoc,Perturb.sign_sq,one_mul] at h
  exact h

lemma increment (hs : 0 < s) (f d : ℝ → ℝ)
    (h : ∀ u ∈ Icc 0 s, HasDerivAt f (d u) u) :
    ∃ u ∈ Ioo 0 s, f s - f 0 = d u * s := by
  obtain ⟨u,hu,he⟩ := exists_hasDerivAt_eq_slope f d hs
    (fun v hv => (h v hv).continuousAt.continuousWithinAt)
    (fun v hv => h v (Ioo_subset_Icc_self hv))
  rw [sub_zero,eq_div_iff hs.ne'] at he
  exact ⟨u,hu,he.symm⟩

lemma signed_of_path (hk : 3 ≤ k) (hs : 0 < s)
    (hv : ∀ u ∈ Icc 0 s, Velocity x u)
    (hpos : ∀ u ∈ Icc 0 s, Function.Injective (x u) ∧ ∀ t, 0 ≤ spline k (x u) t) :
    Signed k (x s) (x 0) := by
  constructor
  · intro j hj
    obtain ⟨u,_,hu⟩ := increment hs (fun v => ∑ i, x v i ^ j) (fun _ => 0)
      (fun v h => moment_deriv hk (hv v h) (hpos v h).1 hj)
    rw [zero_mul,sub_eq_zero] at hu
    exact hu
  intro t
  obtain ⟨u,hu,he⟩ := increment hs (fun v => (-1:ℝ)^k * Phi k t (x v))
    (fun v => (k:ℝ) * spline k (x v) t) (fun v h => phi_deriv hk (hv v h) t)
  apply sub_nonneg.mp
  rw [he]
  exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) ((hpos _ (Ioo_subset_Icc_self hu)).2 t)) hs.le

lemma near_inside {n : ℕ} {z : Fin n → ℝ}
    (hz : ∀ i, z i ∈ Ioo (-radius) radius) :
    ∀ᶠ y in 𝓝 z, Inside (-radius) radius y := by
  apply eventually_all.mpr
  intro i
  have h : ∀ᶠ y in 𝓝 z, y i ∈ Ioo (-radius) radius :=
    (continuousAt_apply i z).tendsto (Ioo_mem_nhds (hz i).1 (hz i).2)
  exact h.mono fun _ hu => Ioo_subset_Icc_self hu

lemma positive_interval {P : ℝ → Prop} (h : ∀ᶠ u in 𝓝 (0:ℝ), P u) :
    ∃ s > 0, ∀ u ∈ Icc 0 s, P u :=
  mem_nhdsGE_iff_exists_Icc_subset.mp (nhdsWithin_le_nhds h)

lemma raw_failure_of (hk : 3 ≤ k)
    (hp : ∀ z : Fin (k+3) → ℝ, Function.Injective z →
      (∀ i : Fin 6, z (Fin.castLE (by omega : 6 ≤ k+3) i) = six i) →
      ∀ᶠ y in 𝓝 z, Function.Injective y ∧ ∀ t, 0 ≤ spline k y t) :
    ∃ (x y : Fin (k+3) → ℝ) (s : ℝ), 0 < s ∧ Inside (-radius) radius x ∧
      Inside (-radius) radius y ∧ Signed k x y ∧
      rootsPoly x - rootsPoly y = C (((-1:ℝ)^(k+1))*s) * (X^2+C 10) := by
  obtain ⟨z,hz,h6,hz'⟩ := base_nodes hk
  obtain ⟨x,h0,hc,hd⟩ := root_path hk z hz
  have ht : Tendsto x (𝓝 0) (𝓝 z) := h0 ▸ hc.tendsto
  have hnear := ht.eventually ((near_inside hz').and (hp z hz h6))
  obtain ⟨s,hs,hs'⟩ := positive_interval (hd.and hnear)
  have hend := hs' s (right_mem_Icc.mpr hs.le)
  refine ⟨x s,z,s,hs,hend.2.1,fun i => Ioo_subset_Icc_self (hz' i),?_,?_⟩
  · rw [← h0]
    exact signed_of_path hk hs (fun u hu => (hs' u hu).1.2)
      (fun u hu => (hs' u hu).2.2)
  rw [hend.1.1,add_sub_cancel_left]

end Brady.Threshold.Lift
end
end

/- 27   NodeSix -/

section

/-!
# The six-node quadratic spline

For the nodes −3, −2, −1, 1, 2, 3 we compute the speeds exactly.
The spline is strictly positive on the middle compact interval
[-5/2,5/2], with the same nonzero signs at the two extreme nodes
for all sufficiently small perturbations.
-/

noncomputable section
namespace Brady.Threshold.Nodes
open Finset Filter Set
open scoped Topology

lemma derivative_if {n : ℕ} (x : Fin n → ℝ) (i : Fin n) :
    (rootsPoly x).derivative.eval (x i) = ∏ j, if j = i then 1 else (x i-x j) := by
  rw [eval_derivative,← Finset.mul_prod_erase _ (fun j => if j = i then 1 else x i-x j)
    (mem_univ i),if_pos rfl,one_mul]
  exact Finset.prod_congr rfl fun j hj => (if_neg (mem_erase.mp hj).1).symm

def sixSpeed : Fin 6 → ℝ := ![-19/240,7/30,-11/48,11/48,-7/30,19/240]

lemma speed_six (i : Fin 6) : speed six i = sixSpeed i := by
  rw [speed,derivative_if]
  simp only [Fin.prod_univ_succ,Fin.ext_iff,Fin.val_succ,Fin.val_zero,
    six, Matrix.cons_val_zero, Matrix.cons_val_succ]
  fin_cases i <;> norm_num [six,sixSpeed]

lemma six_formula (t : ℝ) :
    spline 3 six t =
      -19/240 * max (-3-t) 0 ^ 2 +
      (7/30 * max (-2-t) 0 ^ 2 +
      (-11/48 * max (-1-t) 0 ^ 2 +
      (11/48 * max (1-t) 0 ^ 2 +
      (-7/30 * max (2-t) 0 ^ 2 + 19/240 * max (3-t) 0 ^ 2)))) := by
  simp only [spline, speed_six]
  norm_num [Fin.sum_univ_succ,six,sixSpeed,hinge]

lemma six_positive {t : ℝ} (ht : t ∈ Icc (-(5:ℝ)/2) (5/2)) :
    0 < spline 3 six t := by
  obtain ⟨ht₁,ht₂⟩ := ht
  have lo (s : ℝ) (h : s ≤ t) : max (s-t) 0 = 0 := max_eq_right (sub_nonpos.mpr h)
  have hi (s : ℝ) (h : t ≤ s) : max (s-t) 0 = s-t := max_eq_left (sub_nonneg.mpr h)
  rw [six_formula,lo (-3) (by linarith),hi 3 (by linarith)]
  rcases le_total t (-2) with h|h
  · rw [hi (-2) h,hi (-1) (by linarith),hi 1 (by linarith),hi 2 (by linarith)]
    nlinarith [mul_self_pos.mpr (show t+3 ≠ 0 by linarith)]
  rw [lo (-2) h]
  rcases le_total t (-1) with h'|h'
  · rw [hi (-1) h',hi 1 (by linarith),hi 2 (by linarith)]
    nlinarith [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr h')]
  rw [lo (-1) h']
  rcases le_total t 1 with h₁|h₁
  · rw [hi 1 h₁,hi 2 (by linarith)]
    nlinarith [sq_nonneg t]
  rw [lo 1 h₁]
  rcases le_total t 2 with h₂|h₂
  · rw [hi 2 h₂]
    nlinarith [mul_nonneg (sub_nonneg.mpr h₁) (sub_nonneg.mpr h₂)]
  rw [lo 2 h₂]
  nlinarith [mul_self_pos.mpr (show 3-t ≠ 0 by linarith)]

end Brady.Threshold.Nodes
end
end

/- 28   NodeBase -/

section

/-!
# Positivity near the initial six-node configuration

The compact middle interval is handled by joint continuity. On either
outer ray only the corresponding endpoint may contribute, after subtracting
the cancelling quadratic polynomial on the left.
-/

noncomputable section
namespace Brady.Threshold.Nodes
open Filter Set
open scoped Topology

variable {x : Fin 6 → ℝ}

lemma six_left (hx : Function.Injective x) (hs : speed x 0 < 0)
    (ho : ∀ i, i ≠ 0 → -(5:ℝ)/2 ≤ x i) {t : ℝ} (ht : t ≤ -(5:ℝ)/2) :
    0 ≤ spline 3 x t := by
  have hc := cancel (k := 3) (by decide) hx t
  conv_rhs => rw [spline,← sub_zero (∑ i, speed x i * hinge (3-1) t (x i)),← hc,
    ← Finset.sum_sub_distrib]
  rw [Finset.sum_eq_single 0]
  · rw [← mul_sub]
    refine mul_nonneg_of_nonpos_of_nonpos hs.le (sub_nonpos.mpr ?_)
    rcases le_total t (x 0) with h|h
    · rw [hinge,max_eq_left (sub_nonneg.mpr h)]
    · rw [hinge,max_eq_right (sub_nonpos.mpr h),zero_pow (by decide : 3-1 ≠ 0)]
      exact sq_nonneg _
  · intro i _ hi
    rw [hinge,max_eq_left (sub_nonneg.mpr (ht.trans (ho i hi))),sub_self]
  · simp

lemma six_right (hs : 0 < speed x 5)
    (ho : ∀ i, i ≠ 5 → x i ≤ (5:ℝ)/2) {t : ℝ} (ht : (5:ℝ)/2 ≤ t) :
    0 ≤ spline 3 x t := by
  rw [spline,Finset.sum_eq_single 5]
  · exact mul_nonneg hs.le (pow_nonneg (le_max_right _ _) _)
  · intro i _ hi
    rw [hinge,max_eq_right (sub_nonpos.mpr ((ho i hi).trans ht)),
      zero_pow (by decide : 3-1 ≠ 0),mul_zero]
  · simp

lemma middle_near (hs : Function.Injective six) :
    ∀ᶠ x in 𝓝 six, ∀ t ∈ Icc (-(5:ℝ)/2) (5/2), 0 < spline 3 x t := by
  apply isCompact_Icc.eventually_forall_of_forall_eventually
  intro t ht
  exact (joint_cont 3 hs t).tendsto.eventually (eventually_gt_nhds (six_positive ht))

lemma six_begin (hs : Function.Injective six) :
    ∀ᶠ x in 𝓝 six, Function.Injective x ∧ ∀ t, 0 ≤ spline 3 x t := by
  have h₁ : ∀ᶠ x in 𝓝 six, speed x 0 < 0 :=
    (speed_cont hs 0).tendsto.eventually (eventually_lt_nhds
      (show speed six 0 < 0 by rw [speed_six]; norm_num [sixSpeed]))
  have h₂ : ∀ᶠ x in 𝓝 six, 0 < speed x 5 :=
    (speed_cont hs 5).tendsto.eventually (eventually_gt_nhds
      (show 0 < speed six 5 by rw [speed_six]; change (0:ℝ) < 19/240; norm_num))
  have hL : ∀ᶠ x in 𝓝 six, ∀ i, i ≠ 0 → -(5:ℝ)/2 ≤ x i := by
    refine eventually_all.mpr fun i => ?_
    by_cases hi : i = 0
    · exact Eventually.of_forall fun _ h => (h hi).elim
    have h : -(5:ℝ)/2 < six i := by
      fin_cases i <;> first | exact (hi rfl).elim | norm_num [six]
    have hc : ContinuousAt (fun x : Fin 6 → ℝ => x i) six := (continuous_apply i).continuousAt
    exact (hc.tendsto.eventually (eventually_ge_nhds h)).mono fun _ h' _ => h'
  have hR : ∀ᶠ x in 𝓝 six, ∀ i, i ≠ 5 → x i ≤ (5:ℝ)/2 := by
    refine eventually_all.mpr fun i => ?_
    by_cases hi : i = 5
    · exact Eventually.of_forall fun _ h => (h hi).elim
    have h : six i < (5:ℝ)/2 := by
      fin_cases i <;> first | exact (hi rfl).elim | norm_num [six]
    have hc : ContinuousAt (fun x : Fin 6 → ℝ => x i) six := (continuous_apply i).continuousAt
    exact (hc.tendsto.eventually (eventually_le_nhds h)).mono fun _ h' _ => h'
  filter_upwards [near_injective hs,h₁,h₂,hL,hR,middle_near hs] with x hx hx₁ hx₂ hl hr hmid
  refine ⟨hx,fun t => ?_⟩
  rcases le_total t (-(5:ℝ)/2) with ht|ht
  · exact six_left hx hx₁ hl ht
  rcases le_total t ((5:ℝ)/2) with ht'|ht'
  · exact (hmid t ⟨ht,ht'⟩).le
  · exact six_right hx₂ hr ht'

end Brady.Threshold.Nodes
end
end

/- 29   Node -/

section

/-!
# Persistence of nonnegative splines under arbitrary node insertion

Only the first six coordinates are prescribed. Continuity of the projection
dropping the final coordinate lets the initial neighborhood propagate
through the induction.
-/

noncomputable section
namespace Brady.Threshold
open Filter
open scoped Topology

theorem positive_near {k : ℕ} (hk : 3 ≤ k) (z : Fin (k+3) → ℝ)
    (hz : Function.Injective z)
    (hs : ∀ i : Fin 6, z (Fin.castLE (by omega : 6 ≤ k+3) i) = six i) :
    ∀ᶠ x in 𝓝 z, Function.Injective x ∧ ∀ t, 0 ≤ spline k x t := by
  induction k,hk using Nat.le_induction with
  | base =>
    have he : z = six := funext fun i => hs i
    subst z
    exact Nodes.six_begin hz
  | succ k hk ih =>
    have hd : Function.Injective (Nodes.drop z) := hz.comp (Fin.castSucc_injective _)
    have hp := ih (Nodes.drop z) hd (fun i => hs i)
    have hc : ContinuousAt (Nodes.drop : (Fin (k+1+3) → ℝ) → (Fin (k+3) → ℝ)) z :=
      (Nodes.drop_cont _).continuousAt
    filter_upwards [Nodes.near_injective hz,hc.tendsto.eventually hp] with x hx h
    exact ⟨hx,Nodes.lift (by omega : 2 ≤ k) hx h.2⟩

end Brady.Threshold
end
end

/- 30   Lift -/

section

/-!
# A signed comparison with an explicit polynomial difference
-/

noncomputable section
open Polynomial
namespace Brady.Threshold

/-- Integrate the positive spline along the simple-root perturbation from
the six prescribed nodes and their interior extension. -/
theorem raw_failure {k : ℕ} (hk : 3 ≤ k) :
    ∃ (x y : Fin (k+3) → ℝ) (s : ℝ), 0 < s ∧ Inside (-radius) radius x ∧
      Inside (-radius) radius y ∧ Signed k x y ∧
      rootsPoly x - rootsPoly y = C (((-1:ℝ)^(k+1))*s) * (X^2+C 10) :=
  Lift.raw_failure_of hk (positive_near hk)

end Brady.Threshold
end
end

/- 31   SchubrInterval -/

section

/-!
# Higher convex tests on closed intervals

The tests in Schubr's Definition 1.1 need only be continuous at the
endpoints. We contract the lists towards the midpoint, extend the test on
the smaller interval while preserving the sign of its highest derivative,
and pass to the limit.
-/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace Brady.Schubr

/-- Push higher convex order through an increasing affine map. -/
theorem affine_order {k n : ℕ} {x y : Fin n → ℝ} (h : HigherOrder k x y)
    (c : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    HigherOrder k (fun i => c + r * x i) (fun i => c + r * y i) := by
  intro f hf hd
  let F := fun z : ℝ => f (c + z)
  have hF : ContDiff ℝ k F := hf.comp (contDiff_const.add contDiff_id)
  refine h (fun z => F (r * z)) (hF.comp (contDiff_const.mul contDiff_id)) ?_
  intro z
  rw [iteratedDeriv_comp_const_mul hF]
  simp only [F, iteratedDeriv_comp_const_add]
  exact mul_nonneg (pow_nonneg hr k) (hd _)

private theorem primitive {k : ℕ} {u : ℝ → ℝ} (hu : ContDiff ℝ k u) :
    ∃ F : ℝ → ℝ, ContDiff ℝ (k + 1 : ℕ) F ∧ deriv F = u := by
  let F := fun z : ℝ => ∫ t in (0 : ℝ)..z, u t
  have hF (z : ℝ) : HasDerivAt F (u z) z :=
    intervalIntegral.integral_hasDerivAt_right (hu.continuous.intervalIntegrable 0 z)
      hu.continuous.aestronglyMeasurable.stronglyMeasurableAtFilter hu.continuous.continuousAt
  have hd : deriv F = u := funext fun z => (hF z).deriv
  refine ⟨F, ?_, hd⟩
  rw [Nat.cast_succ, contDiff_succ_iff_deriv]
  exact ⟨fun z => (hF z).differentiableAt, fun h => (WithTop.coe_ne_top h).elim,
    by rw [hd]; exact hu⟩

/-- Extend the highest derivative by constants, then integrate and match
the additive constants one derivative at a time. -/
private theorem extend {a l r b : ℝ} (hal : a < l) (hlr : l < r) (hrb : r < b)
    (k : ℕ) {f : ℝ → ℝ} (hf : ContDiffOn ℝ k f (Ioo a b))
    (hp : ∀ z ∈ Ioo a b, 0 ≤ iteratedDeriv k f z) :
    ∃ F : ℝ → ℝ, ContDiff ℝ k F ∧ (∀ z, 0 ≤ iteratedDeriv k F z) ∧ EqOn f F (Ioo l r) := by
  induction k generalizing f with
  | zero =>
    let p := fun z : ℝ => max l (min r z)
    have hc : Continuous p := continuous_const.max (continuous_const.min continuous_id)
    have hm (z : ℝ) : p z ∈ Ioo a b :=
      ⟨hal.trans_le (le_max_left _ _), (max_le hlr.le (min_le_left _ _)).trans_lt hrb⟩
    refine ⟨f ∘ p, ?_, ?_, ?_⟩
    · simpa using hf.continuousOn.comp_continuous hc hm
    · intro z
      simpa only [iteratedDeriv_zero, Function.comp_apply] using hp (p z) (hm z)
    · intro z hz
      simp only [Function.comp_apply, p, min_eq_right hz.2.le, max_eq_right hz.1.le]
  | succ k ih =>
    rw [Nat.cast_succ, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo] at hf
    simp only [iteratedDeriv_succ' (n := k)] at hp
    obtain ⟨u, hu, hup, heu⟩ := ih hf.2.2 hp
    obtain ⟨F, hF, hd⟩ := primitive hu
    have he : EqOn (deriv f) (deriv F) (Ioo l r) := by rw [hd]; exact heu
    have hsub : Ioo l r ⊆ Ioo a b := Ioo_subset_Ioo hal.le hrb.le
    have hdiff : DifferentiableOn ℝ F (Ioo l r) :=
      (hF.differentiable (by exact_mod_cast Nat.succ_pos k)).differentiableOn
    obtain ⟨d, hmatch⟩ := isOpen_Ioo.exists_eq_add_of_deriv_eq
      (convex_Ioo l r).isPreconnected (hf.1.mono hsub) hdiff he
    refine ⟨fun z => F z + d, hF.add contDiff_const, ?_, hmatch⟩
    rw [iteratedDeriv_succ' (n := k), deriv_add_const', hd]
    exact hup

/-- The closed-interval test in Definition 1.1, in the unsigned orientation. -/
theorem interval_test {k n : ℕ} {x y : Fin n → ℝ} (h : HigherOrder k x y)
    {a b : ℝ} (hab : a < b) (hx : ∀ i, x i ∈ Icc a b) (hy : ∀ i, y i ∈ Icc a b)
    {f : ℝ → ℝ} (hc : ContinuousOn f (Icc a b)) (hf : ContDiffOn ℝ k f (Ioo a b))
    (hp : ∀ z ∈ Ioo a b, 0 ≤ iteratedDeriv k f z) :
    (∑ i, f (x i)) ≤ ∑ i, f (y i) := by
  let p (r z : ℝ) := (1 - r) * ((a + b) / 2) + r * z
  have hpos {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) : Monotone (p r) :=
    fun _ _ huv => add_le_add le_rfl (mul_le_mul_of_nonneg_left huv hr.1.le)
  have hleft {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) : a < p r a := by
    unfold p
    nlinarith only [mul_pos (sub_pos.mpr hr.2) (sub_pos.mpr hab)]
  have hright {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) : p r b < b := by
    unfold p
    nlinarith only [mul_pos (sub_pos.mpr hr.2) (sub_pos.mpr hab)]
  have ht (z : ℝ) (hz : z ∈ Icc a b) :
      Tendsto (fun r => f (p r z)) (𝓝[<] (1 : ℝ)) (𝓝 (f z)) := by
    apply (hc z hz).tendsto.comp
    rw [tendsto_nhdsWithin_iff]
    constructor
    · have hc' : Continuous (fun r => p r z) :=
        ((continuous_const.sub continuous_id).mul continuous_const).add
          (continuous_id.mul continuous_const)
      simpa only [p, sub_self, zero_mul, zero_add, one_mul] using
        (hc'.continuousAt (x := (1 : ℝ))).continuousWithinAt (s := Iio 1) |>.tendsto
    · filter_upwards [Ioo_mem_nhdsLT (zero_lt_one : (0 : ℝ) < 1)] with r hr
      exact ⟨(hleft hr).le.trans (hpos hr hz.1), (hpos hr hz.2).trans (hright hr).le⟩
  apply le_of_tendsto_of_tendsto
    (tendsto_finset_sum _ (fun i _ => ht (x i) (hx i)))
    (tendsto_finset_sum _ (fun i _ => ht (y i) (hy i)))
  filter_upwards [Ioo_mem_nhdsLT (zero_lt_one : (0 : ℝ) < 1)] with r hr
  obtain ⟨l, hal, hla⟩ := exists_between (hleft hr)
  obtain ⟨u, hbu, hub⟩ := exists_between (hright hr)
  have hlu := (hla.trans_le (hpos hr hab.le)).trans hbu
  obtain ⟨F, hF, hFp, he⟩ := extend hal hlu hub k hf hp
  have hmem (z : ℝ) (hz : z ∈ Icc a b) : p r z ∈ Ioo l u :=
    ⟨hla.trans_le (hpos hr hz.1), (hpos hr hz.2).trans_lt hbu⟩
  have ho : HigherOrder k (fun i => p r (x i)) (fun i => p r (y i)) :=
    affine_order h ((1 - r) * ((a + b) / 2)) hr.1.le
  simp only [fun i => he (hmem _ (hx i)), fun i => he (hmem _ (hy i))]
  exact ho F hF hFp

end Brady.Schubr
end
end

/- 32   SchubrBridge -/

section

/-!
# Equivalence of the two signed test formulations

The derivative test uses only continuity at the endpoints, as in Schubr's
Definition 1.1. The signed truncated-power formulation also records equality
of the lower power sums. That equality already follows by testing polynomials
and their negatives on the derivative side.
-/

noncomputable section
open Set
namespace Brady.Threshold

/-- Equation (1.5) for functions continuous on the closed interval and
continuously differentiable through order `k+1` in its interior. -/
def IntervalTests {n : ℕ} (k : ℕ) (A B : ℝ) (x y : Fin n → ℝ) : Prop :=
  ∀ f : ℝ → ℝ, ContinuousOn f (Icc A B) → ContDiffOn ℝ (k + 1 : ℕ) f (Ioo A B) →
    (∀ u ∈ Ioo A B, 0 ≤ iteratedDeriv (k + 1) f u) →
      (-1 : ℝ) ^ k * (∑ i, f (y i)) ≤ (-1 : ℝ) ^ k * ∑ i, f (x i)

private theorem unsigned_interval {k n : ℕ} (hk : 1 ≤ k) {A B : ℝ} (hAB : A < B)
    {x y : Fin n → ℝ} (hx : Inside A B x) (hy : Inside A B y) :
    (Moments k x y ∧ HOrder k x y) ↔
      ∀ f : ℝ → ℝ, ContinuousOn f (Icc A B) → ContDiffOn ℝ (k + 1 : ℕ) f (Ioo A B) →
        (∀ u ∈ Ioo A B, 0 ≤ iteratedDeriv (k + 1) f u) →
          (∑ i, f (x i)) ≤ ∑ i, f (y i) := by
  rw [← convex_iff hk]
  constructor
  · intro h f hc hf hp
    exact Schubr.interval_test h hAB hx hy hc hf hp
  · intro h f hf hp
    exact h f hf.continuous.continuousOn hf.contDiffOn (fun u _ => hp u)

/-- The comparison using truncated powers is equivalent to the original
closed-interval definition, with its sign convention in both parities. -/
theorem signed_iff_interval {k n : ℕ} (hk : 3 ≤ k) {A B : ℝ} (hAB : A < B)
    (x y : Fin n → ℝ) (hx : Inside A B x) (hy : Inside A B y) :
    Signed k x y ↔ IntervalTests k A B x y := by
  have hk' : 1 ≤ k := by omega
  rcases neg_one_pow_eq_or ℝ k with hs | hs
  · have hm : Moments k x y ↔ Moments k y x :=
      ⟨fun h j hj => (h j hj).symm, fun h j hj => (h j hj).symm⟩
    simp only [Signed, IntervalTests, hs, one_mul]
    rw [hm]
    exact unsigned_interval hk' hAB hy hx
  · simp only [Signed, IntervalTests, hs, neg_one_mul, neg_le_neg_iff]
    exact unsigned_interval hk' hAB hx hy

end Brady.Threshold
end
end

/- 33   Failure -/

section

/-!
# Failure from k+3 variables onwards
-/

noncomputable section
namespace Brady.Threshold

theorem large {k n : ℕ} (hk : 3 ≤ k) (hn : k+3 ≤ n) {A B : ℝ} (hab : A < B) :
    ¬Implication k n A B := by
  have h : Reversal k n A B := by
    induction n, hn using Nat.le_induction with
    | base => exact transfer hab (raw_failure hk)
    | succ n hn ih => exact ih.pad (by omega) hab
  exact h.fails (by omega)

theorem large_interval {k n : ℕ} (hk : 3 ≤ k) (hn : k+3 ≤ n) {A B : ℝ} (hab : A < B) :
    ∃ x y : Fin n → ℝ, Inside A B x ∧ Inside A B y ∧ Moments k x y ∧
      IntervalTests k A B x y ∧ ∃ L, Admissible k n A B L ∧
        L (productPoly x) < L (productPoly y) := by
  have h := large hk hn hab
  unfold Implication at h
  push_neg at h
  obtain ⟨x,y,hx,hy,hs,hl⟩ := h
  exact ⟨x,y,hx,hy,hs.1,(signed_iff_interval hk hab x y hx hy).mp hs,hl⟩

end Brady.Threshold

#print axioms Brady.Threshold.large
#print axioms Brady.Threshold.large_interval
end
end

/- 34   SmallNewton -/

section

/-!
# Initial coefficient matching from power sums

The formal derivative of the product is a sum of products omitting
one factor. Reinstating that factor gives a recursion for the weighted
coefficients of the omitted products. This is Newton's identity in a
form that avoids dividing by a polynomial.
-/

noncomputable section
namespace Brady.Threshold.Small
open Polynomial Finset

variable {n k : ℕ} {x y : Fin n → ℝ}

def skipped (x : Fin n → ℝ) (i : Fin n) : ℝ[X] :=
  ∏ j ∈ univ.erase i, (1 + C (x j) * X)

lemma factor (x : Fin n → ℝ) (i : Fin n) :
    productPoly x = (1 + C (x i)*X) * skipped x i :=
  (mul_prod_erase _ _ (mem_univ i)).symm

lemma first_coeff (x : Fin n → ℝ) : (productPoly x).coeff 0 = 1 := by
  simp [productPoly,coeff_zero_prod]

lemma skipped_zero (x : Fin n → ℝ) (i : Fin n) : (skipped x i).coeff 0 = 1 := by
  simp [skipped,coeff_zero_prod]

lemma skipped_step (x : Fin n → ℝ) (i : Fin n) (j : ℕ) :
    (skipped x i).coeff (j+1) = (productPoly x).coeff (j+1) - x i * (skipped x i).coeff j := by
  rw [factor x i,add_mul,one_mul,mul_assoc,coeff_add,coeff_C_mul,coeff_X_mul,add_sub_cancel_right]

lemma product_derivative (x : Fin n → ℝ) :
    (productPoly x).derivative = ∑ i, C (x i) * skipped x i := by
  have hd : (productPoly x).derivative =
      ∑ i, skipped x i * derivative (1 + C (x i)*X) :=
    Polynomial.derivative_prod (s := (univ : Finset (Fin n)).val)
      (f := fun i => (1 + C (x i)*X))
  rw [hd]
  exact Finset.sum_congr rfl fun i _ => by
    rw [derivative_add,derivative_one,derivative_mul,derivative_C,derivative_X,
      zero_mul,mul_one,zero_add,zero_add,mul_comm]

lemma derivative_coeff (x : Fin n → ℝ) (j : ℕ) :
    (productPoly x).coeff (j+1) * ((j+1:ℕ):ℝ) =
      ∑ i, x i * (skipped x i).coeff j := by
  rw [Nat.cast_add,Nat.cast_one,← coeff_derivative,product_derivative,finset_sum_coeff]
  simp only [coeff_C_mul]

lemma skipped_sum (he : Moments k x y) (j : ℕ)
    (hc : ∀ d ≤ j, (productPoly x).coeff d = (productPoly y).coeff d)
    (r : ℕ) (hr : r+j ≤ k) :
    (∑ i, x i ^ r * (skipped x i).coeff j) =
      ∑ i, y i ^ r * (skipped y i).coeff j := by
  induction j generalizing r with
  | zero =>
    simp only [skipped_zero,mul_one]
    exact he r hr
  | succ j ih =>
    have aux (z : Fin n → ℝ) :
        (∑ i, z i ^ r * (skipped z i).coeff (j+1)) =
          (∑ i, z i ^ r) * (productPoly z).coeff (j+1) -
            (∑ i, z i ^ (r+1) * (skipped z i).coeff j) := by
      simp only [skipped_step z _ j,mul_sub,pow_succ,mul_assoc,Finset.sum_sub_distrib,
        Finset.sum_mul]
    rw [aux,aux,he r (by omega),hc _ le_rfl,
      ih (fun d hd => hc d (by omega)) (r+1) (by omega)]

lemma coeff_match (he : Moments k x y) (j : ℕ) (hj : j ≤ k) :
    (productPoly x).coeff j = (productPoly y).coeff j := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    cases j with
    | zero => rw [first_coeff,first_coeff]
    | succ j =>
      apply mul_right_cancel₀ (Nat.cast_ne_zero (R := ℝ) |>.mpr (Nat.succ_ne_zero j))
      rw [derivative_coeff,derivative_coeff]
      simpa only [pow_one] using skipped_sum he j
        (fun d hd => ih d (by omega) (by omega)) 1 (by omega)

end Brady.Threshold.Small
end
end

/- 35   SmallReflect -/

section

/-!
# The last two possible coefficients and reflection

Reflection is taken at the number of entries, even when the degree of
the product drops. This preserves the formula when some entries vanish.
-/

noncomputable section
namespace Brady.Threshold.Small
open Polynomial Finset

variable {n k : ℕ} {x y : Fin n → ℝ}

lemma factor_degree (a : ℝ) : (1+C a*X).natDegree ≤ 1 :=
  (natDegree_add_le _ _).trans (max_le (by simp) ((natDegree_C_mul_le _ _).trans (by simp)))

lemma product_degree (x : Fin n → ℝ) : (productPoly x).natDegree ≤ n := by
  unfold productPoly
  refine (natDegree_prod_le _ _).trans ?_
  have h := sum_le_sum (s := univ) (fun i _ => factor_degree (x i))
  simpa using h

lemma reflected (x : Fin n → ℝ) :
    reflect n (productPoly x) = ∏ i, (X + C (x i)) := by
  induction n with
  | zero => simp [productPoly,reflect_one]
  | succ n ih =>
    let y := fun i : Fin n => x i.castSucc
    have he : productPoly x = productPoly y * (1+C (x (Fin.last n))*X) :=
      Fin.prod_univ_castSucc (fun i => 1+C (x i)*X)
    rw [he,reflect_mul _ _ (product_degree y) (factor_degree _),
      ih y,reflect_add,reflect_one,reflect_C_mul,reflect_one_X,pow_one,mul_one]
    exact (Fin.prod_univ_castSucc (fun i => X + C (x i))).symm

lemma reversed_eval (x : Fin n → ℝ) (t : ℝ) :
    (reflect n (productPoly x)).eval (-t) = ∏ i, (x i-t) := by
  rw [reflected,eval_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [eval_add,eval_X,eval_C,add_comm,sub_eq_add_neg]

lemma low_coeff (he : Moments k x y) (j : ℕ) (hj : j ≤ k) :
    (productPoly x - productPoly y).coeff j = 0 := by
  rw [coeff_sub,coeff_match he j hj,sub_self]

lemma high_coeff (x y : Fin n → ℝ) (j : ℕ) (hj : n < j) :
    (productPoly x - productPoly y).coeff j = 0 := by
  rw [coeff_sub,coeff_eq_zero_of_natDegree_lt ((product_degree x).trans_lt hj),
    coeff_eq_zero_of_natDegree_lt ((product_degree y).trans_lt hj),sub_self]

lemma equal_products (hn : n ≤ k) (he : Moments k x y) :
    productPoly x = productPoly y := by
  apply sub_eq_zero.mp
  ext j
  rw [coeff_zero]
  rcases le_or_gt j k with h|h
  · exact low_coeff he j h
  · exact high_coeff x y j (hn.trans_lt h)

lemma one_coefficient {x y : Fin (k+1) → ℝ} (he : Moments k x y) :
    ∃ a : ℝ, productPoly x - productPoly y = C a * X^(k+1) := by
  refine ⟨(productPoly x - productPoly y).coeff (k+1),?_⟩
  ext j
  rw [coeff_C_mul,coeff_X_pow]
  by_cases h : j = k+1
  · rw [if_pos h,h,mul_one]
  rw [if_neg h,mul_zero]
  rcases le_or_gt j k with hj|hj
  · exact low_coeff he j hj
  · exact high_coeff x y j (by omega)

lemma two_coefficients {x y : Fin (k+2) → ℝ} (he : Moments k x y) :
    ∃ a b : ℝ, productPoly x - productPoly y = C a * X^(k+1) + C b * X^(k+2) := by
  let P := productPoly x - productPoly y
  refine ⟨P.coeff (k+1),P.coeff (k+2),?_⟩
  ext j
  rw [coeff_add,coeff_C_mul,coeff_C_mul,coeff_X_pow,coeff_X_pow]
  by_cases h₁ : j = k+1
  · rw [if_pos h₁,if_neg (by omega : j ≠ k+2),h₁,mul_one,mul_zero,add_zero]
  rw [if_neg h₁,mul_zero,zero_add]
  by_cases h₂ : j = k+2
  · rw [if_pos h₂,h₂,mul_one]
  rw [if_neg h₂,mul_zero]
  rcases le_or_gt j k with hj|hj
  · exact low_coeff he j hj
  · exact high_coeff x y j (by omega)

lemma reflected_one {x y : Fin (k+1) → ℝ} {a : ℝ}
    (h : productPoly x - productPoly y = C a * X^(k+1)) (t : ℝ) :
    (∏ i, (x i-t)) - (∏ i, (y i-t)) = a := by
  rw [← reversed_eval,← reversed_eval,← eval_sub,← reflect_sub,h,
      reflect_C_mul_X_pow,revAt_le le_rfl,Nat.sub_self,pow_zero,mul_one,eval_C]

lemma reflected_two {x y : Fin (k+2) → ℝ} {a b : ℝ}
    (h : productPoly x - productPoly y = C a * X^(k+1) + C b * X^(k+2)) (t : ℝ) :
    (∏ i, (x i-t)) - (∏ i, (y i-t)) = b-a*t := by
  rw [← reversed_eval,← reversed_eval,← eval_sub,← reflect_sub,h,
      reflect_add,reflect_C_mul_X_pow,reflect_C_mul_X_pow,
      revAt_le (by omega : k+1 ≤ k+2),revAt_le le_rfl,
      show k+2-(k+1) = 1 by omega,Nat.sub_self,pow_zero,pow_one,mul_one,
      eval_add,eval_mul,eval_X,eval_C,eval_C]
  ring

end Brady.Threshold.Small
end
end

/- 36   SmallEnds -/

section

/-!
# Endpoints selected by the signed truncated-power order

The lower endpoint is always attained in y. The upper endpoint is attained
in x for even k and in y for odd k. These choices give the desired signs
of the two products at the endpoints.
-/

noncomputable section
namespace Brady.Threshold.Small
open Finset Set

variable {n k : ℕ} {x y : Fin n → ℝ} {A B t : ℝ}

lemma shifted (h : Moments k x y) (t : ℝ) :
    (∑ i, (x i - t)^k) = ∑ i, (y i - t)^k := by
  simp only [sub_eq_add_neg,add_pow]
  rw [Finset.sum_comm,Finset.sum_comm (s := univ)]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [← Finset.sum_mul,← Finset.sum_mul,← Finset.sum_mul,← Finset.sum_mul,
    h j (Nat.le_of_lt_succ (mem_range.mp hj))]

lemma decompose (hk : 1 ≤ k) (z t : ℝ) :
    (z-t)^k = hinge k t z + (-1:ℝ)^k * hinge k z t := by
  rcases le_total t z with h|h
  · rw [hinge,hinge,max_eq_left (sub_nonneg.mpr h),max_eq_right (sub_nonpos.mpr h),
      zero_pow (Nat.ne_of_gt hk),mul_zero,add_zero]
  · rw [hinge,hinge,max_eq_right (sub_nonpos.mpr h),max_eq_left (sub_nonneg.mpr h),
      zero_pow (Nat.ne_of_gt hk),zero_add,← neg_pow,neg_sub]

lemma lower_order (hk : 1 ≤ k) (h : Signed k x y) (t : ℝ) :
    (∑ i, hinge k (x i) t) ≤ ∑ i, hinge k (y i) t := by
  have he := shifted h.1 t
  simp only [decompose hk,Finset.sum_add_distrib,← Finset.mul_sum] at he
  have ht := h.2 t
  unfold Phi at ht
  rcases neg_one_pow_eq_or ℝ k with hs|hs <;> rw [hs] at he ht <;> linarith

lemma zero_hinges {w : Fin n → ℝ}
    (h : (∑ i, (max (w i) 0)^k) ≤ 0) (i : Fin n) : w i ≤ 0 := by
  have hi := (single_le_sum (s := univ) (f := fun j => (max (w j) 0)^k)
    (fun j _ => pow_nonneg (le_max_right _ _) _) (mem_univ i)).trans h
  by_contra! hp
  exact (not_lt.mpr hi) (pow_pos (hp.trans_le (le_max_left _ _)) k)

lemma left_bound (hk : 1 ≤ k) (h : Signed k x y) (ht : ∀ i, t ≤ y i) :
    ∀ i, t ≤ x i := by
  have h₀ := lower_order hk h t
  have hz : (∑ i, hinge k (y i) t) = 0 := by
    simp only [hinge,max_eq_right (sub_nonpos.mpr (ht _)),zero_pow (Nat.ne_of_gt hk),
      Finset.sum_const_zero]
  rw [hz] at h₀
  exact fun i => sub_nonpos.mp (zero_hinges (w := fun j => t - x j) h₀ i)

lemma right_bound (hk : 1 ≤ k) (h : Phi k t y ≤ Phi k t x) (ht : ∀ i, x i ≤ t) :
    ∀ i, y i ≤ t := by
  have hz : Phi k t x = 0 := by
    simp only [Phi,hinge,max_eq_right (sub_nonpos.mpr (ht _)),zero_pow (Nat.ne_of_gt hk),
      Finset.sum_const_zero]
  rw [hz] at h
  exact fun i => sub_nonpos.mp (zero_hinges (w := fun j => y j - t) h i)

lemma lower_end (hk : 1 ≤ k) (hn : 0 < n) (hy : Inside A B y) (h : Signed k x y) :
    ∃ t ∈ Icc A B, (∀ i, t ≤ x i) ∧ (∀ i, t ≤ y i) ∧
      (∏ i, (y i-t)) ≤ ∏ i, (x i-t) := by
  obtain ⟨i,_,hi⟩ := univ.exists_min_image y ⟨⟨0,hn⟩,mem_univ _⟩
  have h₁ (j) := hi j (mem_univ _)
  have h₂ := left_bound hk h h₁
  refine ⟨y i,hy i,h₂,h₁,?_⟩
  rw [prod_eq_zero (f := fun j => y j - y i) (mem_univ i) (sub_self (y i))]
  exact prod_nonneg fun j _ => sub_nonneg.mpr (h₂ j)

lemma product_neg (x : Fin (k+2) → ℝ) (t : ℝ) :
    (∏ i, (x i-t)) = (-1:ℝ)^k * ∏ i, (t-x i) := by
  have eq (i) : x i - t = (-1:ℝ) * (t - x i) := by ring
  simp only [eq,prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,pow_add,neg_one_sq,mul_one]

lemma upper_end (hk : 1 ≤ k) {x y : Fin (k+2) → ℝ}
    (hx : Inside A B x) (hy : Inside A B y) (h : Signed k x y) :
    ∃ t ∈ Icc A B, (∀ i, x i ≤ t) ∧ (∀ i, y i ≤ t) ∧
      (∏ i, (x i-t)) ≤ ∏ i, (y i-t) := by
  rcases neg_one_pow_eq_or ℝ k with hs|hs
  · obtain ⟨i,_,hi⟩ := univ.exists_max_image x univ_nonempty
    have h₁ (j) := hi j (mem_univ _)
    have h₂ := right_bound hk (by simpa only [hs,one_mul] using h.2 (x i)) h₁
    refine ⟨x i,hx i,h₁,h₂,?_⟩
    rw [prod_eq_zero (f := fun j => x j - x i) (mem_univ i) (sub_self (x i)),product_neg y,hs,one_mul]
    exact prod_nonneg fun j _ => sub_nonneg.mpr (h₂ j)
  · obtain ⟨i,_,hi⟩ := univ.exists_max_image y univ_nonempty
    have h₁ (j) := hi j (mem_univ _)
    have h₂ := right_bound hk (by simpa only [hs,neg_one_mul,neg_le_neg_iff] using h.2 (y i)) h₁
    refine ⟨y i,hy i,h₂,h₁,?_⟩
    rw [prod_eq_zero (f := fun j => y j - y i) (mem_univ i) (sub_self (y i)),product_neg x,hs,neg_one_mul]
    exact neg_nonpos.mpr (prod_nonneg fun j _ => sub_nonneg.mpr (h₂ j))

end Brady.Threshold.Small
end
end

/- 37   Small -/

section

/-!
# The implication for n ≤ k+2

The difference of the two products has at most two possible coefficients.
In the two-coefficient case reflection gives an affine polynomial b−at.
Its endpoint signs show that the difference of the original products
is a nonnegative multiple of one of the admissibility tests.
-/

noncomputable section
namespace Brady.Threshold
open Polynomial Set

namespace Small
variable {k : ℕ} {A B a b t T : ℝ} {L : ℝ[X] →ₗ[ℝ] ℝ}

lemma admissible_empty (hab : A < B) (hL : Admissible k (k+1) A B L) :
    0 ≤ L (X^(k+1)) := by
  have h := hL (fun _ => A) (fun _ => ⟨le_rfl,hab.le⟩)
  simpa [productPoly] using h

lemma admissible_one (hL : Admissible k (k+2) A B L) {c : ℝ} (hc : c ∈ Icc A B) :
    0 ≤ L (X^(k+1) * (1 + C c * X)) := by
  have h := hL (fun _ => c) (fun _ => hc)
  simpa [productPoly,show k+2-(k+1) = 1 by omega] using h

lemma affine_sign (hL : Admissible k (k+2) A B L)
    (ht : t ∈ Icc A B) (hT : T ∈ Icc A B) (hg : t < T)
    (h₁ : 0 ≤ b-a*t) (h₂ : b-a*T ≤ 0) :
    0 ≤ L (C a * X^(k+1) + C b * X^(k+2)) := by
  have h₃ : a*t ≤ b := sub_nonneg.mp h₁
  have h₄ : b ≤ a*T := sub_nonpos.mp h₂
  have ha : 0 ≤ a := by
    by_contra! hn
    exact (not_lt.mpr (h₃.trans h₄)) (mul_lt_mul_of_neg_left hg hn)
  rcases ha.eq_or_lt with h|h
  · have hb : b = 0 := by rw [← h,zero_mul] at h₃ h₄; exact h₄.antisymm h₃
    simp [← h,hb]
  let c := b/a
  have hc : c ∈ Icc A B := by
    refine ⟨ht.1.trans ((le_div_iff₀ h).mpr ?_),((div_le_iff₀ h).mpr ?_).trans hT.2⟩
    · rwa [mul_comm]
    · rwa [mul_comm T]
  have hb : b = a*c := (mul_div_cancel₀ b h.ne').symm
  have he : C a * X^(k+1) + C b * X^(k+2) = a • (X^(k+1) * (1 + C c * X)) := by
    rw [smul_eq_C_mul,hb,map_mul,pow_succ X (k+1)]
    ring
  rw [he,L.map_smul,smul_eq_mul]
  exact mul_nonneg h.le (admissible_one hL hc)

lemma one_more (hk : 1 ≤ k) (hab : A < B) : Implication k (k+1) A B := by
  intro x y _ hy h L hL
  obtain ⟨t,_,_,_,ht⟩ := lower_end hk (Nat.succ_pos _) hy h
  obtain ⟨a,ha⟩ := one_coefficient h.1
  have hn : 0 ≤ a := by rw [← reflected_one ha t]; exact sub_nonneg.mpr ht
  apply sub_nonneg.mp
  rw [← L.map_sub,ha,← smul_eq_C_mul,L.map_smul,smul_eq_mul]
  exact mul_nonneg hn (admissible_empty hab hL)

lemma two_more (hk : 1 ≤ k) (A B : ℝ) : Implication k (k+2) A B := by
  intro x y hx hy h L hL
  obtain ⟨t,ht,tx,ty,ht'⟩ := lower_end hk (Nat.succ_pos _) hy h
  obtain ⟨T,hT,xT,yT,hT'⟩ := upper_end hk hx hy h
  rcases ((tx 0).trans (xT 0)).eq_or_lt with he|he
  · have hxy : x = y := by
      funext i
      exact ((xT i).trans (he.ge.trans (ty i))).antisymm ((yT i).trans (he.ge.trans (tx i)))
    rw [hxy]
  obtain ⟨a,b,hab⟩ := two_coefficients h.1
  apply sub_nonneg.mp
  rw [← L.map_sub,hab]
  apply affine_sign hL ht hT he
  · rw [← reflected_two hab t]
    exact sub_nonneg.mpr ht'
  · rw [← reflected_two hab T]
    exact sub_nonpos.mpr hT'

end Small

theorem small {k n : ℕ} (hk : 3 ≤ k) (hn : n ≤ k+2) {A B : ℝ} (hab : A < B) :
    Implication k n A B := by
  rcases le_or_gt n k with h|h
  · intro x y _ _ hs L _
    rw [Small.equal_products h hs.1]
  rcases eq_or_lt_of_le hn with rfl|h'
  · exact Small.two_more (by omega) A B
  have he : n = k+1 := by omega
  subst n
  exact Small.one_more (by omega) hab

end Brady.Threshold
end
end

/- 38   SchubrLists -/

section

/-!
# Two six-point configurations

The lists are written in increasing order. The affine copies lie in the
unit interval and have denominator 32.
-/

noncomputable section
open Set
namespace Brady.Schubr

def X : Fin 6 → ℝ := ![-14, -13, -2, 2, 13, 14]
def Y : Fin 6 → ℝ := ![-16, -8, -7, 7, 8, 16]

def unitEntry (z : ℝ) : ℝ := (16 + z) / 32
def X' (i : Fin 6) : ℝ := unitEntry (X i)
def Y' (i : Fin 6) : ℝ := unitEntry (Y i)

theorem X_strict : StrictMono X := by
  apply Fin.strictMono_iff_lt_succ.mpr
  intro i
  fin_cases i <;> norm_num [X, Matrix.cons_val_two]

theorem Y_strict : StrictMono Y := by
  apply Fin.strictMono_iff_lt_succ.mpr
  intro i
  fin_cases i <;> norm_num [Y, Matrix.cons_val_two]

theorem X_mem (i : Fin 6) : X i ∈ Icc (-16 : ℝ) 16 := by
  fin_cases i <;> norm_num [X]

theorem Y_mem (i : Fin 6) : Y i ∈ Icc (-16 : ℝ) 16 := by
  fin_cases i <;> norm_num [Y]

theorem unitEntry_strict : StrictMono unitEntry := by
  intro u v h
  exact div_lt_div_of_pos_right (add_lt_add_left h 16) (by norm_num)

theorem unitEntry_mem {z : ℝ} (h : z ∈ Icc (-16 : ℝ) 16) :
    unitEntry z ∈ Icc (0 : ℝ) 1 := by
  unfold unitEntry
  constructor <;> linarith [h.1, h.2]

theorem X'_strict : StrictMono X' := unitEntry_strict.comp X_strict
theorem Y'_strict : StrictMono Y' := unitEntry_strict.comp Y_strict

theorem X'_mem (i : Fin 6) : X' i ∈ Icc (0 : ℝ) 1 := unitEntry_mem (X_mem i)
theorem Y'_mem (i : Fin 6) : Y' i ∈ Icc (0 : ℝ) 1 := unitEntry_mem (Y_mem i)

theorem sum_X (g : ℝ → ℝ) :
    (∑ i, g (X i)) = g (-14) + g (-13) + g (-2) + g 2 + g 13 + g 14 := by
  rw [Fin.sum_univ_six]
  rfl

theorem sum_Y (g : ℝ → ℝ) :
    (∑ i, g (Y i)) = g (-16) + g (-8) + g (-7) + g 7 + g 8 + g 16 := by
  rw [Fin.sum_univ_six]
  rfl

/-- The first and third moments vanish and the second is 738 on each side. -/
theorem moments : Moments 3 X Y := by
  intro j hj
  rw [sum_X (fun z => z ^ j), sum_Y (fun z => z ^ j)]
  interval_cases j <;> norm_num

end Brady.Schubr
end
end

/- 39   SchubrHinge -/

section

/-!
# Truncated cubic comparison

The difference of truncated sums is even. Below threshold eight, a direct
expansion bounds the correction to the polynomial part. Above eight, the two
remaining terms on the left are controlled by the largest term on the right.
-/

noncomputable section
open Set
namespace Brady.Schubr

private theorem cube_split (z : ℝ) : max z 0 ^ 3 = z ^ 3 + max (-z) 0 ^ 3 := by
  rcases le_total z 0 with h | h
  · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h)]
    ring
  · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h)]
    ring

private theorem reflect_hinge (t z : ℝ) :
    hinge 3 (-t) z = (z + t) ^ 3 + hinge 3 t (-z) := by
  rw [hinge, hinge, sub_neg_eq_add, cube_split, neg_add, sub_eq_add_neg]

theorem gap_even (t : ℝ) :
    Phi 3 (-t) Y - Phi 3 (-t) X = Phi 3 t Y - Phi 3 t X := by
  rw [Phi, Phi, Phi, Phi, sum_Y, sum_X, sum_Y, sum_X]
  simp only [reflect_hinge, neg_neg]
  ring

private theorem off {t z : ℝ} (h : z ≤ t) : hinge 3 t z = 0 := by
  rw [hinge, max_eq_right (sub_nonpos.mpr h)]
  norm_num

private theorem active {t z : ℝ} (h : t ≤ z) : hinge 3 t z = (z - t) ^ 3 := by
  rw [hinge, max_eq_left (sub_nonneg.mpr h)]

private theorem gap_positive_side {t : ℝ} (ht : 0 ≤ t) :
    Phi 3 t Y - Phi 3 t X =
      hinge 3 t 7 + hinge 3 t 8 + hinge 3 t 16 -
      (hinge 3 t 2 + hinge 3 t 13 + hinge 3 t 14) := by
  rw [Phi, Phi, sum_Y, sum_X, off (show -16 ≤ t by linarith),
    off (show -8 ≤ t by linarith), off (show -7 ≤ t by linarith),
    off (show -14 ≤ t by linarith), off (show -13 ≤ t by linarith),
    off (show -2 ≤ t by linarith)]
  ring

theorem gap_small {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 8) : 0 ≤ Phi 3 t Y - Phi 3 t X := by
  have h7 : (7 - t) ^ 3 ≤ hinge 3 t 7 := by
    rw [hinge, cube_split]
    exact le_add_of_nonneg_right (pow_nonneg (le_max_right _ _) _)
  have h2 : hinge 3 t 2 = (2 - t) ^ 3 + max (t - 2) 0 ^ 3 := by
    rw [hinge, cube_split, neg_sub]
  have ht2 : max (t - 2) 0 ≤ t := max_le (by linarith) ht
  have ht6 : max (t - 2) 0 ≤ 6 := max_le (by linarith) (by norm_num)
  have hcube : max (t - 2) 0 ^ 3 ≤ 6 * t ^ 2 := by
    rw [pow_succ']
    exact mul_le_mul ht6 (pow_le_pow_left₀ (le_max_right _ _) ht2 2)
      (sq_nonneg _) (by norm_num)
  rw [gap_positive_side ht, active hu, active (show t ≤ 16 by linarith),
    active (show t ≤ 13 by linarith), active (show t ≤ 14 by linarith), h2]
  linarith only [h7, hcube]

private theorem tail_ratio {t z : ℝ} (ht : 8 ≤ t) (hz : z ≤ 14) :
    hinge 3 t z ≤ (3 / 4 : ℝ) ^ 3 * hinge 3 t 16 := by
  have hpos : 0 ≤ max (16 - t) 0 := le_max_right _ _
  have hbound : max (z - t) 0 ≤ (3 / 4 : ℝ) * max (16 - t) 0 := by
    apply max_le
    · linarith only [ht, hz, le_max_left (16 - t) 0]
    · exact mul_nonneg (by norm_num) hpos
  rw [hinge, hinge, ← mul_pow]
  exact pow_le_pow_left₀ (le_max_right _ _) hbound 3

theorem gap_large {t : ℝ} (ht : 8 ≤ t) : 0 ≤ Phi 3 t Y - Phi 3 t X := by
  have hp : 0 ≤ hinge 3 t 16 := pow_nonneg (le_max_right _ _) _
  rw [gap_positive_side (by linarith : 0 ≤ t), off (show 7 ≤ t by linarith), off ht,
    off (show 2 ≤ t by linarith)]
  linarith only [hp, tail_ratio ht (show 13 ≤ 14 by norm_num), tail_ratio ht le_rfl]

theorem hinges : HOrder 3 X Y := by
  have hp (t : ℝ) (ht : 0 ≤ t) : 0 ≤ Phi 3 t Y - Phi 3 t X :=
    (le_total t 8).elim (gap_small ht) gap_large
  intro t
  apply sub_nonneg.mp
  rcases le_total 0 t with h | h
  · exact hp t h
  · rw [← gap_even]
    exact hp (-t) (neg_nonneg.mpr h)

theorem higher : HigherOrder 4 X Y :=
  (convex_iff (q := 3) (by decide) X Y).mpr ⟨moments, hinges⟩

theorem higher_unit : HigherOrder 4 X' Y' := by
  have hu : ∀ z, unitEntry z = 1 / 2 + (1 / 32) * z := by intro z; unfold unitEntry; ring
  unfold X' Y'
  simp only [hu]
  exact affine_order higher _ (by norm_num)

theorem moments_unit : Moments 3 X' Y' :=
  ((convex_iff (q := 3) (by decide) X' Y').mp higher_unit).1

theorem hinges_unit : HOrder 3 X' Y' :=
  ((convex_iff (q := 3) (by decide) X' Y').mp higher_unit).2

end Brady.Schubr
end
end

/- 40   SchubrPoly -/

section

/-!
# Admissible linear functionals and exact coefficient gaps

The functionals are linear on all real polynomials, so in particular on
the subspace of degree at most six. The two free factors in the cone test
are exactly those left over when `n = 6` and `k = 3`.
-/

noncomputable section
open Set Polynomial
namespace Brady.Schubr

def factor (z : ℝ) : Polynomial ℝ := 1 + C z * Polynomial.X

def f {n : ℕ} (x : Fin n → ℝ) : Polynomial ℝ := ∏ i, factor (x i)

theorem degree_bound {n : ℕ} (x : Fin n → ℝ) : (f x).natDegree ≤ n := by
  have hd (z : ℝ) : (factor z).natDegree ≤ 1 := by
    apply (natDegree_add_le _ _).trans
    exact max_le (by simp) ((natDegree_C_mul_le _ _).trans (by simp))
  unfold f
  refine (natDegree_prod_le _ _).trans ((Finset.sum_le_sum (fun i _ => hd (x i))).trans ?_)
  simp

/-- Definition 1.1, equation (1.3), specialized to the present dimensions. -/
def Admissible (a b : ℝ) (A : Polynomial ℝ →ₗ[ℝ] ℝ) : Prop :=
  ∀ z : Fin 2 → ℝ, (∀ i, z i ∈ Icc a b) → 0 ≤ A (Polynomial.X ^ 4 * f z)

def L : Polynomial ℝ →ₗ[ℝ] ℝ := (256 : ℝ) • lcoeff ℝ 4 - lcoeff ℝ 6

def L' : Polynomial ℝ →ₗ[ℝ] ℝ := lcoeff ℝ 5 - (2 : ℝ) • lcoeff ℝ 6

theorem L_apply (Q : Polynomial ℝ) : L Q = 256 * Q.coeff 4 - Q.coeff 6 := rfl

theorem L'_apply (Q : Polynomial ℝ) : L' Q = Q.coeff 5 - 2 * Q.coeff 6 := rfl

private theorem coeff_factor (z : ℝ) (j : ℕ) :
    (factor z).coeff j = (if j = 0 then 1 else 0) + (if j = 1 then z else 0) := by
  rw [factor, coeff_add, coeff_one, coeff_C_mul_X]

private theorem coeff_step (P : Polynomial ℝ) (z : ℝ) (j : ℕ) :
    (P * factor z).coeff j = P.coeff j + if j = 0 then 0 else P.coeff (j - 1) * z := by
  rw [factor, mul_add, mul_one, ← mul_assoc, coeff_add]
  cases j with
  | zero => rw [coeff_mul_X_zero, if_pos rfl]
  | succ j => rw [coeff_mul_X, coeff_mul_C, if_neg (Nat.succ_ne_zero _), Nat.succ_sub_one]

theorem L_test (a b : ℝ) :
    L (Polynomial.X ^ 4 * factor a * factor b) = 256 - a * b := by
  norm_num [L_apply, coeff_step, coeff_X_pow]

theorem L'_test (a b : ℝ) :
    L' (Polynomial.X ^ 4 * factor a * factor b) = a + b - 2 * (a * b) := by
  norm_num [L'_apply, coeff_step, coeff_X_pow]

theorem admissible : Admissible (-16) 16 L := by
  intro z hz
  rw [f, Fin.prod_univ_two, ← mul_assoc, L_test]
  have h (i : Fin 2) : |z i| ≤ 16 := abs_le.mpr (hz i)
  have hmul := mul_le_mul (h 0) (h 1) (abs_nonneg (z 1)) (by norm_num)
  rw [← abs_mul] at hmul
  exact sub_nonneg.mpr ((le_abs_self _).trans (hmul.trans_eq (by norm_num)))

theorem admissible_unit : Admissible 0 1 L' := by
  intro z hz
  rw [f, Fin.prod_univ_two, ← mul_assoc, L'_test]
  linarith only [mul_nonneg (hz 0).1 (sub_nonneg.mpr (hz 1).2),
    mul_nonneg (hz 1).1 (sub_nonneg.mpr (hz 0).2)]

private theorem product_X (g : ℝ → ℝ) :
    f (fun i => g (X i)) = factor (g (-14)) * factor (g (-13)) * factor (g (-2)) *
      factor (g 2) * factor (g 13) * factor (g 14) := by
  rw [f, Fin.prod_univ_six]
  rfl

private theorem product_Y (g : ℝ → ℝ) :
    f (fun i => g (Y i)) = factor (g (-16)) * factor (g (-8)) * factor (g (-7)) *
      factor (g 7) * factor (g 8) * factor (g 16) := by
  rw [f, Fin.prod_univ_six]
  rfl

theorem L_gap : L (f X) - L (f Y) = -25200 := by
  have hx := product_X id
  have hy := product_Y id
  simp only [id_eq] at hx hy
  rw [L_apply, L_apply, hx, hy]
  norm_num [coeff_step, coeff_factor]

theorem L'_gap : L' (f X') - L' (f Y') = -1575 / 33554432 := by
  unfold X' Y'
  rw [L'_apply, L'_apply, product_X unitEntry, product_Y unitEntry]
  norm_num [unitEntry, coeff_step, coeff_factor]

end Brady.Schubr
end
end

/- 41   Schubr -/

section

/-!
# A negative answer to Schubr's Question 1

The order is `k = 3` and the lists have length six. We certify the original
closed-interval tests, global classical derivative tests, the signed hinge
test, and a strict reversal for an admissible linear functional. A second
certificate places all entries in the unit interval.
-/

noncomputable section
open Set
namespace Brady.Schubr

/-- The global classical tests do not require a continuous fourth derivative. -/
def ClassicalTests (x y : Fin 6 → ℝ) : Prop :=
  ∀ g : ℝ → ℝ, (∀ j < 4, Differentiable ℝ (iteratedDeriv j g)) →
    (∀ u, 0 ≤ iteratedDeriv 4 g u) →
    (-1 : ℝ) ^ 3 * (∑ i, g (y i)) ≤ (-1 : ℝ) ^ 3 * ∑ i, g (x i)

/-- All hypotheses of Question 1 together with a witness violating (1.4). -/
structure Counterexample (a b : ℝ) (x y : Fin 6 → ℝ)
    (A : Polynomial ℝ →ₗ[ℝ] ℝ) (δ : ℝ) : Prop where
  endpoints : a < b
  strict_x : StrictMono x
  strict_y : StrictMono y
  inside_x : Threshold.Inside a b x
  inside_y : Threshold.Inside a b y
  moments : Moments 3 x y
  hinges : HOrder 3 x y
  signed : Threshold.Signed 3 x y
  higher : HigherOrder 4 x y
  classical : ClassicalTests x y
  interval : Threshold.IntervalTests 3 a b x y
  degree_x : (f x).natDegree ≤ 6
  degree_y : (f y).natDegree ≤ 6
  admissible : Admissible a b A
  gap : A (f x) - A (f y) = δ
  failure : A (f x) < A (f y)

private theorem assemble {a b : ℝ} {x y : Fin 6 → ℝ}
    {A : Polynomial ℝ →ₗ[ℝ] ℝ} {δ : ℝ} (hab : a < b)
    (hsx : StrictMono x) (hsy : StrictMono y)
    (hx : Threshold.Inside a b x) (hy : Threshold.Inside a b y)
    (hh : HigherOrder 4 x y) (ha : Admissible a b A)
    (hg : A (f x) - A (f y) = δ) (hd : δ < 0) : Counterexample a b x y A δ := by
  obtain ⟨hm, ho⟩ := (convex_iff (q := 3) (by decide) x y).mp hh
  have hs : (-1 : ℝ) ^ 3 = -1 := by norm_num
  have hsgn : Threshold.Signed 3 x y := by
    refine ⟨hm, ?_⟩
    intro t
    rw [hs, neg_one_mul, neg_one_mul, neg_le_neg_iff]
    exact ho t
  have hc : ClassicalTests x y := by
    intro g hdiff hpos
    rw [hs, neg_one_mul, neg_one_mul, neg_le_neg_iff]
    exact (classical_iff (q := 3) x y).mp hh g hdiff hpos
  exact ⟨hab, hsx, hsy, hx, hy, hm, ho, hsgn, hh, hc,
    (Threshold.signed_iff_interval le_rfl hab x y hx hy).mp hsgn,
    degree_bound x, degree_bound y, ha, hg, sub_neg.mp (hg.trans_lt hd)⟩

/-- Integer example on `[-16,16]` with difference exactly `-25200`. -/
theorem counterexample : Counterexample (-16) 16 X Y L (-25200) :=
  assemble (by norm_num) X_strict Y_strict X_mem Y_mem higher admissible L_gap (by norm_num)

/-- Unit-interval example with denominator 32 and the coefficient
functional `e₅ - 2 e₆`. -/
theorem counterexample_unit : Counterexample 0 1 X' Y' L' (-1575 / 33554432) :=
  assemble zero_lt_one X'_strict Y'_strict X'_mem Y'_mem higher_unit admissible_unit
    L'_gap (by norm_num)

theorem Counterexample.refutes {a b δ : ℝ} {x y : Fin 6 → ℝ}
    {A : Polynomial ℝ →ₗ[ℝ] ℝ} (h : Counterexample a b x y A δ) :
    ¬ Threshold.Implication 3 6 a b := by
  intro hq
  apply not_le_of_gt h.failure
  exact hq x y h.inside_x h.inside_y h.signed A h.admissible

theorem question_one_false : ¬ Threshold.Implication 3 6 (-16) 16 :=
  counterexample.refutes

theorem question_one_false_unit : ¬ Threshold.Implication 3 6 0 1 :=
  counterexample_unit.refutes

/-- The failure stated directly with the derivative tests of Definition 1.1. -/
theorem interval_counterexample :
    ¬ (∀ x y : Fin 6 → ℝ, Threshold.Inside 0 1 x → Threshold.Inside 0 1 y →
        Moments 3 x y → Threshold.IntervalTests 3 0 1 x y →
        ∀ A : Polynomial ℝ →ₗ[ℝ] ℝ, Admissible 0 1 A → A (f y) ≤ A (f x)) := by
  intro h
  exact not_le_of_gt counterexample_unit.failure
    (h X' Y' X'_mem Y'_mem moments_unit counterexample_unit.interval L' admissible_unit)

end Brady.Schubr

#print axioms Brady.Threshold.signed_iff_interval
#print axioms Brady.Schubr.counterexample
#print axioms Brady.Schubr.counterexample_unit
#print axioms Brady.Schubr.question_one_false
#print axioms Brady.Schubr.question_one_false_unit
#print axioms Brady.Schubr.interval_counterexample
end
end

/- 42   Threshold -/

section

/-!
# The exact size threshold in Schubr's Question 1
-/

noncomputable section
open Set Polynomial
namespace Brady.Threshold

theorem classification {k n : ℕ} (hk : 3 ≤ k) {A B : ℝ} (hab : A < B) :
    Implication k n A B ↔ n ≤ k+2 := by
  constructor
  · intro h
    by_contra! hn
    exact large hk hn hab h
  exact fun hn => small hk hn hab

/-- Question 1 using the derivative tests as given on the closed interval.
Linear functionals act on polynomials and only see degrees up to n in
the products in this statement. -/
theorem schubr_question_one {k n : ℕ} (hk : 3 ≤ k) {A B : ℝ} (hab : A < B) :
    (∀ x y : Fin n → ℝ, (∀ i, x i ∈ Icc A B) → (∀ i, y i ∈ Icc A B) →
      (∀ f : ℝ → ℝ, ContinuousOn f (Icc A B) →
        ContDiffOn ℝ (k+1 : ℕ) f (Ioo A B) → (∀ u ∈ Ioo A B, 0 ≤ iteratedDeriv (k+1) f u) →
        (-1:ℝ)^k * (∑ i, f (y i)) ≤ (-1:ℝ)^k * (∑ i, f (x i))) →
      ∀ L : ℝ[X] →ₗ[ℝ] ℝ, (∀ z : Fin (n-(k+1)) → ℝ, (∀ i, z i ∈ Icc A B) →
        0 ≤ L (X^(k+1) * ∏ i, (1 + C (z i) * X))) →
        L (∏ i, (1 + C (y i) * X)) ≤ L (∏ i, (1 + C (x i) * X))) ↔ n ≤ k+2 := by
  rw [← classification hk hab]
  constructor
  · intro h x y hx hy hs
    exact h x y hx hy ((signed_iff_interval hk hab x y hx hy).mp hs)
  · intro h x y hx hy hs
    exact h x y hx hy ((signed_iff_interval hk hab x y hx hy).mpr hs)

end Brady.Threshold

#print axioms Brady.Threshold.classification
#print axioms Brady.Threshold.schubr_question_one
end
end

/- 43   Interval -/

section

/-!
# The signed comparison on any real interval

An arbitrary pair of finite lists is contained in a compact subinterval.
The derivative tests on the interval restrict to that subinterval, and
global smooth tests provide the converse implication.
-/

noncomputable section
open Set Polynomial
namespace Brady.Threshold

def OnInterval {n : ℕ} (k : ℕ) (I : Set ℝ) (x y : Fin n → ℝ) : Prop :=
  ∀ f : ℝ → ℝ, ContinuousOn f I → ContDiffOn ℝ (k+1 : ℕ) f (interior I) →
    (∀ u ∈ interior I, 0 ≤ iteratedDeriv (k+1) f u) →
      (-1:ℝ)^k * (∑ i, f (y i)) ≤ (-1:ℝ)^k * ∑ i, f (x i)

def TestsOn (k n : ℕ) (I : Set ℝ) (L : ℝ[X] →ₗ[ℝ] ℝ) : Prop :=
  ∀ z : Fin (n-(k+1)) → ℝ, (∀ i, z i ∈ I) → 0 ≤ L (X^(k+1) * productPoly z)

def ComparisonOn (k n : ℕ) (I : Set ℝ) : Prop :=
  ∀ x y : Fin n → ℝ, (∀ i, x i ∈ I) → (∀ i, y i ∈ I) → OnInterval k I x y →
    ∀ L : ℝ[X] →ₗ[ℝ] ℝ, TestsOn k n I L → L (productPoly y) ≤ L (productPoly x)

namespace Intervals
variable {n k : ℕ} {I : Set ℝ} {x y : Fin n → ℝ}

lemma enclosure (hi : I.OrdConnected) (hab : ∃ a b, a ∈ I ∧ b ∈ I ∧ a < b)
    (hx : ∀ i, x i ∈ I) (hy : ∀ i, y i ∈ I) :
    ∃ A B : ℝ, A < B ∧ Icc A B ⊆ I ∧ Inside A B x ∧ Inside A B y := by
  obtain ⟨a,b,ha,hb,hlt⟩ := hab
  classical
  let F := insert a (insert b (Finset.univ.image x ∪ Finset.univ.image y))
  have hF : F.Nonempty := ⟨a, Finset.mem_insert_self _ _⟩
  have hsub : ∀ v ∈ F, v ∈ I := by
    intro v hv
    simp only [F,Finset.mem_insert,Finset.mem_union,Finset.mem_image,Finset.mem_univ,true_and] at hv
    rcases hv with rfl|rfl|⟨i,rfl⟩|⟨i,rfl⟩
    exacts [ha,hb,hx i,hy i]
  have hmem (v) (hv : v ∈ F) : v ∈ Icc (F.min' hF) (F.max' hF) :=
    ⟨F.min'_le v hv, F.le_max' v hv⟩
  refine ⟨_,_,lt_of_le_of_lt (hmem a (by simp [F])).1
      (hlt.trans_le (hmem b (by simp [F])).2),
    hi.out (hsub _ (F.min'_mem hF)) (hsub _ (F.max'_mem hF)),fun i => hmem _ ?_,fun i => hmem _ ?_⟩
  · simp [F]
  · simp [F]

lemma of_tests (hk : 3 ≤ k) (h : OnInterval k I x y) : Signed k x y := by
  have hu : ∀ f : ℝ → ℝ, ContDiff ℝ (k+1 : ℕ) f →
      (∀ u, 0 ≤ iteratedDeriv (k+1) f u) →
      (-1:ℝ)^k * (∑ i, f (y i)) ≤ (-1:ℝ)^k * ∑ i, f (x i) :=
    fun f hf hp => h f hf.continuous.continuousOn hf.contDiffOn (fun u _ => hp u)
  rcases neg_one_pow_eq_or ℝ k with hs|hs
  · simp only [Signed,hs,one_mul] at *
    obtain ⟨hm,hp⟩ := (convex_iff (q := k) (by omega) y x).mp hu
    exact ⟨fun j hj => (hm j hj).symm,hp⟩
  · simp only [Signed,hs,neg_one_mul,neg_le_neg_iff] at *
    exact (convex_iff (q := k) (by omega) x y).mp hu

lemma to_tests (hk : 3 ≤ k) (hi : I.OrdConnected) (hab : ∃ a b, a ∈ I ∧ b ∈ I ∧ a < b)
    (hx : ∀ i, x i ∈ I) (hy : ∀ i, y i ∈ I) (h : Signed k x y) : OnInterval k I x y := by
  obtain ⟨A,B,hl,hs,hx',hy'⟩ := enclosure hi hab hx hy
  have hint : Ioo A B ⊆ interior I := by
    simpa only [interior_Icc] using interior_mono hs
  intro f hc hd hp
  exact (signed_iff_interval hk hl x y hx' hy').mp h f (hc.mono hs) (hd.mono hint)
    (fun u hu => hp u (hint hu))

lemma short (hk : 3 ≤ k) (hn : n ≤ k+2) (hi : I.OrdConnected)
    (hab : ∃ a b, a ∈ I ∧ b ∈ I ∧ a < b) : ComparisonOn k n I := by
  intro x y hx hy h L hL
  obtain ⟨A,B,hl,hs,hx',hy'⟩ := enclosure hi hab hx hy
  exact small hk hn hl x y hx' hy' (of_tests hk h) L (fun z hz => hL z fun i => hs (hz i))

end Intervals
end Brady.Threshold
end
end

/- 44   Translate -/

section

/-!
# Extracting the second available coefficient at an interval endpoint

Translation in the list variables becomes translation after reflection.
In particular the functional below has the sum of distances from the
endpoint as its value on a test generator, up to an orientation sign.
-/

noncomputable section
namespace Brady.Threshold.Intervals
open Set Polynomial

variable {n k : ℕ} {x y : Fin n → ℝ} {I : Set ℝ} {a b : ℝ}

def shiftedCoeff (k n : ℕ) (a : ℝ) : ℝ[X] →ₗ[ℝ] ℝ where
  toFun P := ((reflect n P).comp (X - C a)).coeff (n-(k+2))
  map_add' P Q := by rw [reflect_add,add_comp,coeff_add]
  map_smul' r P := by
    simp only [RingHom.id_apply,smul_eq_C_mul,reflect_C_mul,mul_comp,C_comp,
      coeff_C_mul,smul_eq_mul]

lemma translated (z : Fin n → ℝ) (a : ℝ) :
    (reflect n (productPoly z)).comp (X - C a) =
      reflect n (productPoly (fun i => z i - a)) := by
  rw [Small.reflected,Small.reflected,prod_comp]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [add_comp,X_comp,C_comp,map_sub]
  ring

lemma scaled_poly (z : Fin n → ℝ) (b : ℝ) :
    productPoly (fun i => b * z i) = (productPoly z).comp (C b * X) := by
  rw [productPoly,productPoly,prod_comp]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [add_comp,one_comp,mul_comp,C_comp,X_comp,map_mul]
  ring

lemma on_list (hn : k+2 ≤ n) (a b : ℝ) (x : Fin n → ℝ) :
    shiftedCoeff k n a (productPoly (rescale a b x)) =
      (productPoly x).coeff (k+2) * b^(k+2) := by
  change ((reflect _ _).comp _).coeff _ = _
  rw [translated,coeff_reflect,revAt_le (by omega),Nat.sub_sub_self hn]
  simp only [rescale,add_sub_cancel_right,scaled_poly,comp_C_mul_X_coeff]

lemma second_coeff (x : Fin n → ℝ) : (productPoly x).coeff 1 = ∑ i, x i := by
  simpa only [Nat.zero_add,Nat.cast_one,mul_one,Small.skipped_zero] using Small.derivative_coeff x 0

lemma on_generator (hn : k+2 ≤ n) (a : ℝ) (z : Fin (n-(k+1)) → ℝ) :
    shiftedCoeff k n a (X^(k+1) * productPoly z) = ∑ i, (z i - a) := by
  have he := reflect_mul ((X:ℝ[X])^(k+1)) (productPoly z)
    (F:=k+1) (by rw [natDegree_X_pow]) (Small.product_degree z)
  rw [Nat.add_sub_of_le (by omega : k+1 ≤ n),reflect_monomial,
      revAt_le (le_refl _),Nat.sub_self,pow_zero,one_mul] at he
  change ((reflect _ _).comp _).coeff _ = _
  rw [he,translated,coeff_reflect,revAt_le (by omega),
    show n-(k+1)-(n-(k+2))=1 by omega,second_coeff]

lemma lower_test (hn : k+2 ≤ n) (ha : ∀ u ∈ I, a ≤ u) :
    TestsOn k n I (shiftedCoeff k n a) := by
  intro z hz
  rw [on_generator hn]
  exact Finset.sum_nonneg fun i _ => sub_nonneg.mpr (ha _ (hz i))

lemma upper_test (hn : k+2 ≤ n) (ha : ∀ u ∈ I, u ≤ a) :
    TestsOn k n I (-shiftedCoeff k n a) := by
  intro z hz
  rw [LinearMap.neg_apply,on_generator hn]
  exact neg_nonneg.mpr (Finset.sum_nonpos fun i _ => sub_nonpos.mpr (ha _ (hz i)))

lemma product_pad (x : Fin n → ℝ) (a : ℝ) :
    productPoly (padded x a) = productPoly x * (1+C a * X) := by
  rw [productPoly,Fin.prod_univ_castSucc]
  simp only [padded,Fin.snoc_castSucc,Fin.snoc_last,productPoly]

lemma coeff_pad (P : ℝ[X]) (a : ℝ) (j : ℕ) :
    (P * (1+C a * X)).coeff (j+1) = P.coeff (j+1) + a * P.coeff j := by
  rw [mul_add,mul_one,coeff_add,← mul_assoc,coeff_mul_X,mul_comm P,coeff_C_mul]

end Brady.Threshold.Intervals
end
end

/- 45   PositivePad -/

section

/-!
# Padding and reflection of a strictly positive counterexample
-/

noncomputable section
namespace Brady.Threshold.Intervals
open Polynomial Set

variable {n k : ℕ} {x y : Fin n → ℝ}

def Counter (k n : ℕ) : Prop :=
  ∃ x y : Fin n → ℝ, (∀ i, 0 < x i) ∧ (∀ i, 0 < y i) ∧ Signed k x y ∧
    (productPoly x - productPoly y).coeff (k+2) < 0

lemma small_positive {c d : ℝ} (hd : d < 0) : ∃ a : ℝ, 0 < a ∧ d+a*c < 0 := by
  rcases le_or_gt c 0 with hc|hc
  · exact ⟨1,one_pos,by linarith⟩
  refine ⟨-d/2/c,div_pos (by linarith) hc,?_⟩
  rw [div_mul_cancel₀ _ hc.ne']
  linarith

lemma pad_pos {a : ℝ} (ha : 0 < a) (hx : ∀ i, 0 < x i) :
    ∀ i, 0 < padded x a i := by
  intro i
  cases i using Fin.lastCases with
  | last => simpa [padded] using ha
  | cast j => simpa [padded] using hx j

lemma pad_counter (h : Counter k n) : Counter k (n+1) := by
  obtain ⟨x,y,hx,hy,hs,hc⟩ := h
  obtain ⟨a,ha,ha'⟩ := small_positive (c:=(productPoly x - productPoly y).coeff (k+1)) hc
  refine ⟨_,_,pad_pos ha hx,pad_pos ha hy,hs.pad a,?_⟩
  rw [product_pad,product_pad,← sub_mul,coeff_pad]
  exact ha'

lemma all_large (hc : Counter k (k+3)) (hn : k+3 ≤ n) : Counter k n := by
  induction n, hn using Nat.le_induction with
  | base => exact hc
  | succ _ _ ih => exact pad_counter ih

lemma neg_moments (h : Signed k x y) : Moments k (-x) (-y) := by
  intro j hj
  have he (z : Fin n → ℝ) :
      (∑ i, (-z) i ^ j) = (-1:ℝ)^j * ∑ i, z i ^ j := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← mul_pow,neg_one_mul,Pi.neg_apply]
  rw [he,he,h.1 j hj]

lemma neg_hinge (hk : 1 ≤ k) (h : Signed k x y) (t : ℝ) :
    Phi k t (-x) ≤ Phi k t (-y) := by
  have he (z : Fin n → ℝ) : Phi k t (-z) = ∑ i, hinge k (z i) (-t) := by
    simp only [Phi,Pi.neg_apply,hinge]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [show -z i - t = -t - z i by ring]
  rw [he,he]
  exact Small.lower_order hk h _

lemma reflected_coeff (x : Fin n → ℝ) (k : ℕ) :
    (productPoly (-x)).coeff (k+2) = (productPoly x).coeff (k+2) * (-1:ℝ)^k := by
  have he : -x = fun i => -1 * x i := by funext i; simp
  rw [he,scaled_poly,comp_C_mul_X_coeff,pow_add,neg_one_sq,mul_one]

lemma neg_counter (hk : 1 ≤ k) (hc : Counter k n) :
    ∃ x y : Fin n → ℝ, (∀ i, x i < 0) ∧ (∀ i, y i < 0) ∧ Signed k x y ∧
      0 < (productPoly x - productPoly y).coeff (k+2) := by
  obtain ⟨x,y,hx,hy,hs,hc⟩ := hc
  rw [coeff_sub,sub_neg] at hc
  have hx' (i) : (-x) i < 0 := neg_lt_zero.mpr (hx i)
  have hy' (i) : (-y) i < 0 := neg_lt_zero.mpr (hy i)
  rcases neg_one_pow_eq_or ℝ k with e|e
  · refine ⟨-y,-x,hy',hx',⟨fun j hj => (neg_moments hs j hj).symm,?_⟩,?_⟩
    · intro t
      rw [e,one_mul,one_mul]
      exact neg_hinge hk hs t
    · rw [coeff_sub,reflected_coeff,reflected_coeff,e,mul_one,mul_one,sub_pos]
      exact hc
  · refine ⟨-x,-y,hx',hy',⟨neg_moments hs,?_⟩,?_⟩
    · intro t
      rw [e,neg_one_mul,neg_one_mul,neg_le_neg_iff]
      exact neg_hinge hk hs t
    · rw [coeff_sub,reflected_coeff,reflected_coeff,e]
      linarith

end Brady.Threshold.Intervals
end
end

/- 46   PositiveRootPath -/

section

/-!
# Simple-root perturbation by a quadratic

The local inverse argument works for any quadratic without real zeros.
The root speeds then have that same quadratic as their numerator.
-/

noncomputable section
namespace Brady.Threshold.PositiveRoot
open Polynomial Filter
open scoped Topology

variable {n k : ℕ} {z x : Fin n → ℝ} {D : ℝ[X]}

def rate (D : ℝ[X]) (z : Fin n → ℝ) (i : Fin n) : ℝ :=
  D.eval (z i) / (rootsPoly z).derivative.eval (z i)

def level (D : ℝ[X]) (k : ℕ) (z : Fin n → ℝ) (t : ℝ) : ℝ :=
  (-1:ℝ)^k * ((rootsPoly z).eval t / D.eval t)

def slope (D : ℝ[X]) (k : ℕ) (z : Fin n → ℝ) (i : Fin n) : ℝ :=
  (-1:ℝ)^k * ((rootsPoly z).derivative.eval (z i) / D.eval (z i))

lemma slope_ne (hD : ∀ t : ℝ, D.eval t ≠ 0) (k : ℕ)
    (hz : Function.Injective z) (i : Fin n) : slope D k z i ≠ 0 :=
  mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
    (div_ne_zero (Perturb.roots_simple hz i) (hD _))

lemma slope_inv (D : ℝ[X]) (k : ℕ) (z : Fin n → ℝ) (i : Fin n) :
    (slope D k z i)⁻¹ = (-1:ℝ)^k * rate D z i := by
  rw [slope,mul_inv,← inv_pow,inv_neg_one,inv_div,rate]

lemma level_derivative (hD : ∀ t : ℝ, D.eval t ≠ 0)
    (k : ℕ) (z : Fin n → ℝ) (i : Fin n) :
    HasStrictDerivAt (level D k z) (slope D k z i) (z i) := by
  have h := (((rootsPoly z).hasStrictDerivAt (z i)).fun_div
    (D.hasStrictDerivAt (z i)) (hD _)).const_mul ((-1:ℝ)^k)
  rw [Perturb.roots_zero,zero_mul,sub_zero,pow_two,mul_div_mul_right _ _ (hD _)] at h
  exact h

lemma branch (hD : ∀ t : ℝ, D.eval t ≠ 0) (k : ℕ)
    (hz : Function.Injective z) (i : Fin n) :
    ∃ g : ℝ → ℝ, g 0 = z i ∧ ∀ᶠ s in 𝓝 (0:ℝ), ContinuousAt g s ∧
      ∀ᶠ u in 𝓝 s, level D k z (g u) = u := by
  have h := (level_derivative hD k z i).hasStrictFDerivAt_equiv (slope_ne hD k hz i)
  let e := h.toOpenPartialHomeomorph (level D k z)
  have he : level D k z (z i) = 0 := by rw [level,Perturb.roots_zero,zero_div,mul_zero]
  have hs : z i ∈ e.source := h.mem_toOpenPartialHomeomorph_source
  have ht : (0:ℝ) ∈ e.target := by
    rw [← he]
    exact e.map_source hs
  refine ⟨e.symm,?_,?_⟩
  · rw [← he]
    exact e.left_inv hs
  filter_upwards [e.open_target.mem_nhds ht] with s hst
  exact ⟨e.continuousAt_symm hst,e.eventually_right_inverse hst⟩

lemma polynomial (hD : ∀ t : ℝ, D.eval t ≠ 0) (hd : D.natDegree < n)
    (hx : Function.Injective x) {s : ℝ} (h : ∀ i, level D k z (x i) = s) :
    rootsPoly x = rootsPoly z + C (((-1:ℝ)^(k+1))*s) * D := by
  have hd' : (C (((-1:ℝ)^(k+1))*s) * D).degree < (rootsPoly z).degree := by
    apply degree_lt_degree
    rw [Perturb.roots_degree]
    exact (natDegree_C_mul_le _ _).trans_lt hd
  apply eq_of_degree_le_of_eval_index_eq Finset.univ hx.injOn
  · rw [degree_eq_natDegree (Perturb.roots_monic x).ne_zero,Perturb.roots_degree,
      Finset.card_univ,Fintype.card_fin]
  · rw [degree_add_eq_left_of_degree_lt hd',degree_eq_natDegree (Perturb.roots_monic x).ne_zero,
      degree_eq_natDegree (Perturb.roots_monic z).ne_zero,
      Perturb.roots_degree,Perturb.roots_degree]
  · exact (Perturb.roots_monic x).trans ((Perturb.roots_monic z).add_of_left hd').symm
  intro i _
  have he : (rootsPoly z).eval (x i) / D.eval (x i) = (-1:ℝ)^k * s := by
    rw [← h i,level,← mul_assoc,Perturb.sign_sq,one_mul]
  rw [Perturb.roots_zero,eval_add,eval_mul,eval_C,(div_eq_iff (hD _)).mp he,
    pow_succ,mul_neg_one,neg_mul,neg_mul,add_neg_cancel]

lemma level_shift (hD : ∀ t : ℝ, D.eval t ≠ 0) {s : ℝ}
    (he : rootsPoly x = rootsPoly z + C (((-1:ℝ)^(k+1))*s) * D) :
    level D k z = fun t => s + level D k x t := by
  funext t
  rw [level,level,he,eval_add,eval_mul,eval_C,add_div,
    mul_div_cancel_right₀ _ (hD t),mul_add,pow_succ,mul_neg_one,
    neg_mul,mul_neg,← mul_assoc,Perturb.sign_sq,one_mul]
  ring

lemma path (k : ℕ) (hD : ∀ t : ℝ, D.eval t ≠ 0) (hd : D.natDegree < n)
    (hz : Function.Injective z) :
    ∃ x : ℝ → Fin n → ℝ, x 0 = z ∧ ContinuousAt x 0 ∧
      ∀ᶠ s in 𝓝 (0:ℝ),
        rootsPoly (x s) = rootsPoly z + C (((-1:ℝ)^(k+1))*s) * D ∧
        Function.Injective (x s) ∧
        ∀ i, HasDerivAt (fun u => x u i) (((-1:ℝ)^k) * rate D (x s) i) s := by
  choose g hg0 hg using branch hD k hz
  let x : ℝ → Fin n → ℝ := fun s i => g i s
  have h0 : x 0 = z := funext hg0
  have hc : ContinuousAt x 0 := continuousAt_pi.mpr fun i => (hg i).self_of_nhds.1
  have hi := Perturb.distinct_near hc (show Function.Injective (x 0) by rwa [h0])
  refine ⟨x,h0,hc,?_⟩
  filter_upwards [hi,eventually_all.mpr hg] with s hsi hs
  have he := polynomial (x := x s) (z := z) (s := s) (k := k) hD hd hsi
    (fun i => (hs i).2.self_of_nhds)
  refine ⟨he,hsi,?_⟩
  intro i
  have hdz : HasStrictDerivAt (level D k z) (slope D k (x s) i) (x s i) := by
    rw [level_shift hD he]
    exact (level_derivative hD k (x s) i).const_add s
  rw [← slope_inv]
  exact HasDerivAt.of_local_left_inverse (hs i).1 hdz.hasDerivAt
    (slope_ne hD k hsi i) (hs i).2

end Brady.Threshold.PositiveRoot
end
end

/- 47   PositiveRootFlow -/

section

/-!
# A signed comparison from nonnegative splines with quadratic numerators

The coefficient extraction argument applies to every numerator of
degree at most two. Along the resulting branch the moments of order
at most k stay constant, and the signed sums of truncated powers increase.
-/

noncomputable section
namespace Brady.Threshold.PositiveRoot
open Polynomial Filter Set
open scoped Topology

variable {k : ℕ} {D : ℝ[X]} {z : Fin (k+3) → ℝ} {x : ℝ → Fin (k+3) → ℝ} {s : ℝ}

def Flow (D : ℝ[X]) (x : ℝ → Fin (k+3) → ℝ) (s : ℝ) : Prop :=
  ∀ i, HasDerivAt (fun u => x u i) (((-1:ℝ)^k) * rate D (x s) i) s

def gate (k : ℕ) (D : ℝ[X]) (z : Fin (k+3) → ℝ) (t : ℝ) : ℝ :=
  ∑ i, rate D z i * hinge (k-1) t (z i)

lemma vanish (hd : D.natDegree ≤ 2) (hz : Function.Injective z)
    (j : ℕ) (hj : j < k) :
    (∑ i, rate D z i * z i ^ j) = 0 := by
  have he : (D * X^j).natDegree < k+2 := by
    refine lt_of_le_of_lt natDegree_mul_le ?_
    rw [natDegree_X_pow]
    omega
  have h := Nodes.weighted_top hz (D * X^j) he.le
  rw [coeff_eq_zero_of_natDegree_lt he] at h
  simpa only [rate,eval_mul,eval_pow,eval_X,div_mul_eq_mul_div] using h

lemma moment_deriv (hk : 3 ≤ k) (hd : D.natDegree ≤ 2) (hv : Flow D x s)
    (hi : Function.Injective (x s)) {j : ℕ} (hj : j ≤ k) :
    HasDerivAt (fun u => ∑ i, x u i ^ j) 0 s := by
  have he := vanish hd hi (j-1) (by omega)
  have h (i : Fin (k+3)) : HasDerivAt (fun u => x u i ^ j)
      (((j:ℝ) * (-1:ℝ)^k) * (rate D (x s) i * x s i ^ (j-1))) s := by
    convert (hv i).pow j using 1
    ring
  have hsum := HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => h i)
  rw [← Finset.mul_sum,he,mul_zero] at hsum
  exact hsum

lemma phi_deriv (hk : 3 ≤ k) (hv : Flow D x s) (t : ℝ) :
    HasDerivAt (fun u => (-1:ℝ)^k * Phi k t (x u)) ((k:ℝ) * gate k D (x s) t) s := by
  have hflip (j : ℕ) (a : ℝ) : hinge j (-a) (-t) = hinge j t a := by
    rw [hinge,hinge,neg_sub_neg]
  have hd (i : Fin (k+3)) : HasDerivAt (fun u => hinge k t (x u i))
      (((-1:ℝ)^k * (k:ℝ)) * (rate D (x s) i * hinge (k-1) t (x s i))) s := by
    have h := (Nodes.hinge_deriv (k := k) (by omega) (-t) (-(x s i))).comp s (hv i).neg
    simp only [Function.comp_def,Pi.neg_apply,hflip] at h
    convert h using 1
    ring
  have hsum := HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => hd i)
  rw [← Finset.mul_sum] at hsum
  have h := hsum.const_mul ((-1:ℝ)^k)
  rw [← mul_assoc,← mul_assoc,Perturb.sign_sq,one_mul] at h
  exact h

lemma signed (hk : 3 ≤ k) (hd : D.natDegree ≤ 2) (hs : 0 < s)
    (hv : ∀ u ∈ Icc 0 s, Flow D x u)
    (hi : ∀ u ∈ Icc 0 s, Function.Injective (x u))
    (hp : ∀ u ∈ Icc 0 s, ∀ t, 0 ≤ gate k D (x u) t) :
    Signed k (x s) (x 0) := by
  constructor
  · intro j hj
    obtain ⟨u,_,hu⟩ := Lift.increment hs (fun v => ∑ i, x v i ^ j) (fun _ => 0)
      (fun v h => moment_deriv hk hd (hv v h) (hi v h) hj)
    rw [zero_mul,sub_eq_zero] at hu
    exact hu
  intro t
  obtain ⟨u,hu,he⟩ := Lift.increment hs (fun v => (-1:ℝ)^k * Phi k t (x v))
    (fun v => (k:ℝ) * gate k D (x v) t) (fun v h => phi_deriv hk (hv v h) t)
  apply sub_nonneg.mp
  rw [he]
  exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hp _ (Ioo_subset_Icc_self hu) t)) hs.le

lemma comparison (hk : 3 ≤ k) (hD : ∀ t : ℝ, D.eval t ≠ 0) (hd : D.natDegree ≤ 2)
    (hz : Function.Injective z) (hz₀ : ∀ i, 0 < z i)
    (hp : ∀ᶠ w in 𝓝 z, ∀ t, 0 ≤ gate k D w t) :
    ∃ (x : Fin (k+3) → ℝ) (s : ℝ), 0 < s ∧ (∀ i, 0 < x i) ∧ Signed k x z ∧
      rootsPoly x - rootsPoly z = C (((-1:ℝ)^(k+1))*s) * D := by
  have hpos : ∀ᶠ w in 𝓝 z, ∀ i, 0 < w i := by
    refine eventually_all.mpr fun i => ?_
    exact (continuousAt_apply i z).tendsto.eventually (eventually_gt_nhds (hz₀ i))
  obtain ⟨x,h0,hc,hx⟩ := path k hD (by omega : D.natDegree < k+3) hz
  have ht : Tendsto x (𝓝 0) (𝓝 z) := h0 ▸ hc.tendsto
  obtain ⟨s,hs,ha⟩ := Lift.positive_interval (hx.and (ht.eventually (hpos.and hp)))
  have he := ha s (right_mem_Icc.mpr hs.le)
  refine ⟨x s,s,hs,he.2.1,?_,?_⟩
  · rw [← h0]
    exact signed hk hd hs (fun u hu => (ha u hu).1.2.2)
      (fun u hu => (ha u hu).1.2.1) (fun u hu => (ha u hu).2.2)
  rw [he.1.1,add_sub_cancel_left]

end Brady.Threshold.PositiveRoot
end
end

/- 48   PositiveRootPolynomial -/

section

/-!
# The quadratic and its effect on the product coefficients

The transformed quadratic has coefficients 1961/100, 39/50, 1961/100.
The alternating signs in the reciprocal transform make the middle
coefficient of the product difference negative.
-/

noncomputable section
namespace Brady.Threshold.PositiveRoot
open Polynomial

def quadratic : ℝ[X] :=
  C (1961/100) * X^2 + C (39/50) * X + C (1961/100)

lemma quad_eval (t : ℝ) :
    quadratic.eval t = radius^2*(t-1)^2 + 10*(1+t)^2 := by
  simp only [quadratic,eval_add,eval_mul,eval_pow,eval_X,eval_C,radius]
  ring

lemma quad_ne (t : ℝ) : quadratic.eval t ≠ 0 := by
  apply ne_of_gt
  simp only [quadratic,eval_add,eval_mul,eval_pow,eval_X,eval_C]
  nlinarith [sq_nonneg (t+1),sq_nonneg t]

lemma quad_degree : quadratic.natDegree ≤ 2 := by
  rw [quadratic,natDegree_add_C]
  exact (natDegree_add_le _ _).trans (max_le
    ((natDegree_C_mul_le _ _).trans (by simp))
    ((natDegree_C_mul_le _ _).trans (by simp)))

lemma reciprocal_injective (n : ℕ) : Function.Injective (reciprocal n) := by
  intro P Q h
  have hz : reciprocal n (P-Q) = 0 := by rw [map_sub,h,sub_self]
  have he : (P-Q).comp (-X) = 0 := reflect_eq_zero_iff.mp hz
  have hh := congrArg (fun f : ℝ[X] => f.comp (-X)) he
  apply sub_eq_zero.mp
  simpa only [comp_assoc,neg_comp,X_comp,neg_neg,comp_X,zero_comp] using hh

lemma reciprocal_power {n j : ℕ} (hj : j ≤ n) (a : ℝ) :
    reciprocal n (C a * X^j) = C (a * (-1:ℝ)^j) * X^(n-j) := by
  have h : ((X:ℝ[X])^j).comp (-X) = C ((-1:ℝ)^j) * X^j := by
    rw [pow_comp,X_comp,map_pow,map_neg,map_one,← mul_pow,neg_one_mul]
  change reflect n ((C a * X^j).comp (-X)) = _
  rw [mul_comp,C_comp,h,← mul_assoc,← map_mul,reflect_C_mul_X_pow,revAt_le hj]

lemma reciprocal_quadratic (k : ℕ) (s : ℝ) :
    reciprocal (k+3) (X^(k+1) * (C (s*(1961/100)) + C (-(s*(39/50))) * X +
      C (s*(1961/100)) * X^2)) =
      C (((-1:ℝ)^(k+1))*s) * quadratic := by
  have he : X^(k+1) * (C (s*(1961/100)) + C (-(s*(39/50))) * X +
        C (s*(1961/100)) * X^2) =
      C (s*(1961/100)) * X^(k+1) + C (-(s*(39/50))) * X^(k+2) +
        C (s*(1961/100)) * X^(k+3) := by
    ring
  rw [he,map_add,map_add,reciprocal_power (by omega : k+1 ≤ k+3),
    reciprocal_power (by omega : k+2 ≤ k+3),reciprocal_power le_rfl,
    show k+3-(k+1)=2 by omega,show k+3-(k+2)=1 by omega,Nat.sub_self,pow_zero,pow_one,
    pow_succ (-1:ℝ) (k+2),pow_succ (-1:ℝ) (k+1)]
  simp only [quadratic,map_mul,map_neg,map_one]
  ring

lemma coefficient_pattern {k : ℕ} {x y : Fin (k+3) → ℝ} {s : ℝ}
    (h : rootsPoly x - rootsPoly y = C (((-1:ℝ)^(k+1))*s) * quadratic) :
    productPoly x - productPoly y = X^(k+1) *
      (C (s*(1961/100)) + C (-(s*(39/50))) * X + C (s*(1961/100)) * X^2) := by
  apply reciprocal_injective (k+3)
  rw [map_sub,(reciprocal_product x).1,(reciprocal_product y).1,h,reciprocal_quadratic]

end Brady.Threshold.PositiveRoot
end
end

/- 49   PositiveRootCore -/

section

/-!
# From projected nodes to positive product comparisons
-/

noncomputable section
namespace Brady.Threshold.PositiveRoot
open Polynomial Filter
open scoped Topology

lemma witness_of {k : ℕ} (hk : 3 ≤ k)
    (hp : ∃ z : Fin (k+3) → ℝ, Function.Injective z ∧ (∀ i, 0 < z i) ∧
      ∀ᶠ w in 𝓝 z, ∀ t, 0 ≤ ∑ i,
        ((radius^2 * (w i-1)^2 + 10*(1+w i)^2) / (rootsPoly w).derivative.eval (w i)) *
          hinge (k-1) t (w i)) :
    ∃ (x y : Fin (k+3) → ℝ) (s : ℝ), (∀ i, 0 < x i) ∧ (∀ i, 0 < y i) ∧
      Signed k x y ∧ 0 < s ∧
      productPoly x - productPoly y = X^(k+1) *
        (C (s*(1961/100)) + C (-(s*(39/50))) * X + C (s*(1961/100)) * X^2) := by
  obtain ⟨z,hz,hz₀,h⟩ := hp
  have hn : ∀ᶠ w in 𝓝 z, ∀ t, 0 ≤ gate k quadratic w t := by
    simpa only [gate,rate,quad_eval] using h
  obtain ⟨x,s,hs,hx,hxz,he⟩ := comparison hk quad_ne quad_degree hz hz₀ hn
  exact ⟨x,z,s,hx,hz₀,hxz,hs,coefficient_pattern he⟩

end Brady.Threshold.PositiveRoot
end
end

/- 50   ProjectMap -/

section

/-!
# Projective transport of nodal weights

The map from the positive half-line to the original interval sends a
difference to a positive multiple of that difference. In the product
of all the differences at one node this leaves a common denominator
and a power of the factor at that node.
-/

noncomputable section
namespace Brady.Threshold.Project
open Finset Set

def toHalf (x : ℝ) : ℝ := (x + radius) / (radius - x)

def fromHalf (w : ℝ) : ℝ := radius * (w-1) / (1+w)

lemma radius_pos : 0 < radius := by norm_num [radius]

lemma toHalf_pos {x : ℝ} (hx : x ∈ Ioo (-radius) radius) : 0 < toHalf x :=
  div_pos (neg_lt_iff_pos_add.mp hx.1) (sub_pos.mpr hx.2)

lemma retract {x : ℝ} (hx : x ∈ Ioo (-radius) radius) : fromHalf (toHalf x) = x := by
  have hd := sub_pos.mpr hx.2
  have ht : 0 < 1 + toHalf x := by have := toHalf_pos hx; positivity
  rw [fromHalf,div_eq_iff ht.ne',toHalf]
  field_simp
  ring

lemma fromHalf_cont {w : ℝ} (hw : 0 < w) : ContinuousAt fromHalf w := by
  unfold fromHalf
  exact (continuous_const.mul (continuous_id'.sub continuous_const)).continuousAt.div
    (continuous_const.add continuous_id').continuousAt (by dsimp; positivity)

lemma difference {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    fromHalf u - fromHalf v = 2*radius*(u-v) / ((1+u)*(1+v)) := by
  unfold fromHalf
  field_simp
  ring

lemma hinge_from (q : ℕ) {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    hinge q (fromHalf v) (fromHalf u) =
      (2*radius)^q / ((1+u)^q * (1+v)^q) * hinge q v u := by
  have hp : 0 ≤ 2*radius / ((1+u)*(1+v)) := by have := radius_pos; positivity
  rw [hinge,hinge,difference hu hv,mul_div_right_comm,
    ← mul_zero (2*radius / ((1+u)*(1+v))),← mul_max_of_nonneg _ _ hp,mul_pow,div_pow,
    mul_pow (1+u),mul_zero]

lemma numerator {u : ℝ} (hu : 0 < u) :
    radius^2 * (u-1)^2 + 10*(1+u)^2 = (1+u)^2 * ((fromHalf u)^2 + 10) := by
  unfold fromHalf
  field_simp

variable {q : ℕ} {w : Fin (q+4) → ℝ}

lemma denominator (w : Fin (q+4) → ℝ) (i : Fin (q+4)) :
    (∏ j ∈ univ.erase i, (1+w i)*(1+w j)) =
      (1+w i)^(q+2) * ∏ j, (1+w j) := by
  rw [prod_mul_distrib,prod_const,card_erase_of_mem (mem_univ i),card_univ,
    Fintype.card_fin,show q + 4 - 1 = q+3 from rfl,pow_succ _ (q+2),mul_assoc,
    mul_prod_erase _ (fun j => 1+w j) (mem_univ i)]

lemma derivative_from (hw : ∀ j, 0 < w j) (i : Fin (q+4)) :
    (rootsPoly (fromHalf ∘ w)).derivative.eval (fromHalf (w i)) =
      (2*radius)^(q+3) * (rootsPoly w).derivative.eval (w i) /
      ((1+w i)^(q+2) * ∏ j, (1+w j)) := by
  change (rootsPoly (fromHalf ∘ w)).derivative.eval ((fromHalf ∘ w) i) = _
  rw [Nodes.eval_derivative,Nodes.eval_derivative]
  simp only [Function.comp_apply]
  rw [prod_congr rfl (fun j _ => difference (hw i) (hw j)),prod_div_distrib,denominator,
    prod_mul_distrib,prod_const,card_erase_of_mem (mem_univ i),card_univ,
    Fintype.card_fin,show q + 4 - 1 = q+3 from rfl]

lemma transport_term (hw : ∀ j, 0 < w j) (hi : Function.Injective w)
    {t : ℝ} (ht : 0 < t) (i : Fin (q+4)) :
    (radius^2*(w i-1)^2 + 10*(1+w i)^2) / (rootsPoly w).derivative.eval (w i) *
      hinge q t (w i) =
    ((2*radius)^3 * (1+t)^q / ∏ j, (1+w j)) *
      (speed (fromHalf ∘ w) i * hinge q (fromHalf t) (fromHalf (w i))) := by
  have hr := radius_pos
  have hprod : 0 < ∏ j, (1+w j) := prod_pos fun j _ => by have := hw j; positivity
  have hd := Nodes.derivative_ne hi i
  have hu := hw i
  rw [numerator hu, speed,Function.comp_apply,derivative_from hw,hinge_from q hu ht,
    pow_add (2*radius) q, pow_add (1+w i) q]
  field_simp

end Brady.Threshold.Project
end
end

/- 51   Project -/

section

/-!
# Nonnegative splines near a configuration of positive nodes

Pull the old neighborhood back under the inverse projective map. The
spline acquires a positive factor at every positive threshold. For
nonpositive thresholds the hinge is a polynomial at all the nodes,
and the leading coefficient of its weighted interpolant vanishes.
-/

noncomputable section
namespace Brady.Threshold
open Polynomial Filter Finset
open scoped Topology

namespace Project

variable {q : ℕ} {w : Fin (q+4) → ℝ}

lemma cancel_left (hw : ∀ j, 0 < w j) (hi : Function.Injective w) {t : ℝ} (ht : t ≤ 0) :
    (∑ i, ((radius^2*(w i-1)^2 + 10*(1+w i)^2) / (rootsPoly w).derivative.eval (w i)) *
      hinge q t (w i)) = 0 := by
  let N : ℝ[X] := C (radius^2) * (X-C 1)^2 + C 10 * (X-C (-1))^2
  let Q : ℝ[X] := N * (X-C t)^q
  have hN : N.natDegree ≤ 2 := by
    refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
    all_goals
      refine natDegree_mul_le.trans ?_
      rw [natDegree_C,natDegree_pow,natDegree_X_sub_C,mul_one,zero_add]
  have hQ : Q.natDegree < q+1+2 := by
    refine lt_of_le_of_lt natDegree_mul_le ?_
    rw [natDegree_pow,natDegree_X_sub_C,mul_one]
    omega
  rw [← coeff_eq_zero_of_natDegree_lt hQ,← Nodes.weighted_top (k := q+1) hi Q hQ.le]
  refine sum_congr rfl fun i _ => ?_
  rw [hinge,max_eq_left (sub_nonneg.mpr (ht.trans (hw i).le))]
  simp only [Q,N,eval_mul,eval_pow,eval_sub,eval_add,eval_C,eval_X,
    sub_neg_eq_add,add_comm (w i) 1,div_mul_eq_mul_div]

lemma transport (hw : ∀ j, 0 < w j) (hi : Function.Injective w)
    (hs : ∀ t, 0 ≤ spline (q+1) (fromHalf ∘ w) t) (t : ℝ) :
    0 ≤ ∑ i, ((radius^2*(w i-1)^2 + 10*(1+w i)^2) / (rootsPoly w).derivative.eval (w i)) *
      hinge q t (w i) := by
  rcases le_or_gt t 0 with ht | ht
  · exact (cancel_left hw hi ht).ge
  have hr := radius_pos
  have hprod : 0 < ∏ j, (1+w j) := prod_pos fun j _ => by have := hw j; positivity
  have hfactor : 0 < (2*radius)^3 * (1+t)^q / ∏ j, (1+w j) := by positivity
  rw [sum_congr rfl (fun i _ => transport_term hw hi ht i),← Finset.mul_sum]
  exact mul_nonneg hfactor.le (hs (fromHalf t))

end Project

open Project in
theorem project_nodes {k : ℕ} (hk : 3 ≤ k) :
    ∃ z : Fin (k+3) → ℝ, Function.Injective z ∧ (∀ i, 0 < z i) ∧
      ∀ᶠ w in 𝓝 z, ∀ t, 0 ≤ ∑ i,
        ((radius^2*(w i-1)^2 + 10*(1+w i)^2) / (rootsPoly w).derivative.eval (w i)) *
          hinge (k-1) t (w i) := by
  obtain ⟨x,hx,hs,hr⟩ := base_nodes hk
  let z := toHalf ∘ x
  have hp : ∀ i, 0 < z i := fun i => toHalf_pos (hr i)
  have he : fromHalf ∘ z = x := funext fun i => retract (hr i)
  have hi : Function.Injective z :=
    Function.Injective.of_comp (f := fromHalf) (by rwa [he])
  have hlim : Tendsto (fun w : Fin (k+3) → ℝ => fromHalf ∘ w) (𝓝 z) (𝓝 x) := by
    rw [← he]
    refine tendsto_pi_nhds.mpr fun i => ?_
    have hc : Tendsto (fun w : Fin (k+3) → ℝ => w i) (𝓝 z) (𝓝 (z i)) :=
      (continuous_apply i).continuousAt.tendsto
    exact (fromHalf_cont (hp i)).tendsto.comp hc
  have hn : ∀ᶠ w in 𝓝 z, ∀ i, 0 < w i := eventually_all.mpr fun i =>
    (continuous_apply i).continuousAt.tendsto.eventually (eventually_gt_nhds (hp i))
  refine ⟨z,hi,hp,?_⟩
  filter_upwards [hn,hlim.eventually (positive_near hk x hx hs)] with w hw hh
  cases k with
  | zero => omega
  | succ q => exact transport hw hh.1.of_comp hh.2

end Brady.Threshold
end
end

/- 52   PositiveRoot -/

section

/-!
# Positive witnesses in dimension k+3

The product difference has a positive coefficient of order k+1
and a negative coefficient of order k+2.
-/

noncomputable section
namespace Brady.Threshold
open Polynomial

theorem positive_witness {k : ℕ} (hk : 3 ≤ k) :
    ∃ (x y : Fin (k+3) → ℝ) (c₀ c₁ c₂ : ℝ),
      (∀ i, 0 < x i) ∧ (∀ i, 0 < y i) ∧ Signed k x y ∧ 0 < c₀ ∧ c₁ < 0 ∧
      productPoly x - productPoly y = X^(k+1) * (C c₀ + C c₁ * X + C c₂ * X^2) := by
  obtain ⟨x,y,s,hx,hy,hxy,hs,he⟩ := PositiveRoot.witness_of hk (project_nodes hk)
  exact ⟨x,y,s*(1961/100),-(s*(39/50)),s*(1961/100),hx,hy,hxy,
    mul_pos hs (by norm_num),neg_neg_of_pos (mul_pos hs (by norm_num)),he⟩

end Brady.Threshold
end
end

/- 53   Approach -/

section

/-!
# Moving the witnesses into a proper interval
-/

noncomputable section
namespace Brady.Threshold.Intervals
open Polynomial Set Filter Topology

variable {n k : ℕ} {x y : Fin n → ℝ} {I : Set ℝ} {a b : ℝ}

lemma positive_counter (hk : 3 ≤ k) (hn : k+3 ≤ n) : Counter k n := by
  apply all_large _ hn
  obtain ⟨x,y,c₀,c₁,c₂,hx,hy,hs,_,h₁,he⟩ := positive_witness hk
  refine ⟨x,y,hx,hy,hs,?_⟩
  rw [he,coeff_X_pow_mul',if_pos (by omega),show k+2-(k+1) = 1 by omega,
      coeff_add,coeff_add,coeff_C_succ,coeff_mul_X,coeff_C_zero,coeff_C_mul_X_pow]
  simpa only [if_neg (by decide : (1:ℕ) ≠ 2),zero_add,add_zero] using h₁

lemma shrink (ho : IsOpen I) (ha : a ∈ I) (x y : Fin n → ℝ) :
    ∃ b : ℝ, 0 < b ∧ (∀ i, rescale a b x i ∈ I) ∧ (∀ i, rescale a b y i ∈ I) := by
  have near (z : Fin n → ℝ) : ∀ᶠ b in 𝓝 (0 : ℝ), ∀ i, rescale a b z i ∈ I := by
    apply eventually_all.mpr
    intro i
    have ht : ContinuousAt (fun b => b * z i + a) (0:ℝ) :=
      (continuousAt_id.mul continuousAt_const).add continuousAt_const
    exact ht.tendsto (ho.mem_nhds (by simpa only [zero_mul,zero_add] using ha))
  obtain ⟨b,hb,h⟩ := mem_nhdsGE_iff_exists_Icc_subset.mp
    (nhdsWithin_le_nhds ((near x).and (near y)))
  exact ⟨b,hb,h (right_mem_Icc.mpr hb.le)⟩

lemma shrink_positive (x y : Fin n → ℝ) (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i)
    (hab : a < b) :
    ∃ c : ℝ, 0 < c ∧ (∀ i, rescale a c x i ∈ Ioo a b) ∧
      (∀ i, rescale a c y i ∈ Ioo a b) := by
  obtain ⟨c,hc,h₁,h₂⟩ := shrink isOpen_Iio (mem_Iio.mpr hab) x y
  exact ⟨c,hc,fun i => ⟨lt_add_of_pos_left _ (mul_pos hc (hx i)),h₁ i⟩,
    fun i => ⟨lt_add_of_pos_left _ (mul_pos hc (hy i)),h₂ i⟩⟩

lemma shrink_negative (x y : Fin n → ℝ) (hx : ∀ i, x i < 0) (hy : ∀ i, y i < 0)
    (hab : a < b) :
    ∃ c : ℝ, 0 < c ∧ (∀ i, rescale b c x i ∈ Ioo a b) ∧
      (∀ i, rescale b c y i ∈ Ioo a b) := by
  obtain ⟨c,hc,h₁,h₂⟩ := shrink isOpen_Ioi (mem_Ioi.mpr hab) x y
  exact ⟨c,hc,fun i => ⟨h₁ i,add_lt_of_neg_left _ (mul_neg_of_pos_of_neg hc (hx i))⟩,
    fun i => ⟨h₂ i,add_lt_of_neg_left _ (mul_neg_of_pos_of_neg hc (hy i))⟩⟩

lemma proper_side (hi : I.OrdConnected) (hne : I ≠ univ) : BddBelow I ∨ BddAbove I := by
  by_contra! h
  apply hne
  apply eq_univ_of_forall
  intro t
  obtain ⟨l,hl,hle⟩ := not_bddBelow_iff.mp h.1 t
  obtain ⟨r,hr,hre⟩ := not_bddAbove_iff.mp h.2 t
  exact hi.out hl hr ⟨hle.le,hre.le⟩

lemma lower_part (hi : I.OrdConnected) (hb : b ∈ I) : Ioo (sInf I) b ⊆ I := by
  intro t ht
  obtain ⟨l,hl,hlt⟩ := exists_lt_of_csInf_lt ⟨b,hb⟩ ht.1
  exact hi.out hl hb ⟨hlt.le,ht.2.le⟩

lemma upper_part (hi : I.OrdConnected) (ha : a ∈ I) : Ioo a (sSup I) ⊆ I := by
  intro t ht
  obtain ⟨r,hr,htr⟩ := exists_lt_of_lt_csSup ⟨a,ha⟩ ht.2
  exact hi.out ha hr ⟨ht.1.le,htr.le⟩

end Brady.Threshold.Intervals
end
end

/- 54   Proper -/

section

/-!
# Polynomial comparison on each proper interval

The two possible finite endpoints correspond to opposite signs of the
second available coefficient. The witnesses lie in the interior.
-/

noncomputable section
namespace Brady.Threshold.Intervals
open Polynomial Set

variable {n k : ℕ} {I : Set ℝ}

theorem proper_failure (hk : 3 ≤ k) (hn : k+3 ≤ n) (hi : I.OrdConnected)
    (hab : ∃ a b, a ∈ I ∧ b ∈ I ∧ a < b) (hne : I ≠ univ) :
    ∃ x y : Fin n → ℝ, (∀ i, x i ∈ interior I) ∧ (∀ i, y i ∈ interior I) ∧
      OnInterval k I x y ∧ ∃ L, TestsOn k n I L ∧ L (productPoly x) < L (productPoly y) := by
  obtain ⟨a,b,ha,hb,hlt⟩ := hab
  have hg : ∃ a b, a ∈ I ∧ b ∈ I ∧ a < b := ⟨a,b,ha,hb,hlt⟩
  have hn' : k+2 ≤ n := by omega
  have hc := positive_counter hk hn
  rcases proper_side hi hne with hl|hu
  · obtain ⟨x,y,hx,hy,hs,hc⟩ := hc
    obtain ⟨c,hc',h₁,h₂⟩ := shrink_positive x y hx hy ((csInf_le hl ha).trans_lt hlt)
    have hin := lower_part hi hb
    have hio := interior_maximal hin isOpen_Ioo
    refine ⟨_,_,fun i => hio (h₁ i),fun i => hio (h₂ i),
      to_tests hk hi hg (fun i => hin (h₁ i)) (fun i => hin (h₂ i)) (hs.rescale _ hc'),
      _,lower_test hn' (fun _ hz => csInf_le hl hz),?_⟩
    rw [on_list hn',on_list hn',← sub_neg,← sub_mul,← coeff_sub]
    exact mul_neg_of_neg_of_pos hc (pow_pos hc' _)
  · obtain ⟨x,y,hx,hy,hs,hc⟩ := neg_counter (by omega) hc
    obtain ⟨c,hc',h₁,h₂⟩ := shrink_negative x y hx hy (hlt.trans_le (le_csSup hu hb))
    have hin := upper_part hi ha
    have hio := interior_maximal hin isOpen_Ioo
    refine ⟨_,_,fun i => hio (h₁ i),fun i => hio (h₂ i),
      to_tests hk hi hg (fun i => hin (h₁ i)) (fun i => hin (h₂ i)) (hs.rescale _ hc'),
      _,upper_test hn' (fun _ hz => le_csSup hu hz),?_⟩
    rw [LinearMap.neg_apply,LinearMap.neg_apply,neg_lt_neg_iff,
      on_list hn',on_list hn',← sub_pos,← sub_mul,← coeff_sub]
    exact mul_pos hc (pow_pos hc' _)

theorem proper_iff (hk : 3 ≤ k) (hi : I.OrdConnected)
    (hab : ∃ a b, a ∈ I ∧ b ∈ I ∧ a < b) (hne : I ≠ univ) :
    ComparisonOn k n I ↔ n ≤ k+2 := by
  refine ⟨fun h => ?_,fun hn => short hk hn hi hab⟩
  by_contra! hn
  obtain ⟨x,y,hx,hy,ht,L,hL,hlt⟩ := proper_failure hk hn hi hab hne
  exact hlt.not_ge (h x y (fun i => interior_subset (hx i)) (fun i => interior_subset (hy i))
    ht L hL)

theorem unit_reversal (hk : 3 ≤ k) (hn : k+3 ≤ n) :
    ∃ x y : Fin n → ℝ, (∀ i, x i ∈ Ioo (0:ℝ) 1) ∧ (∀ i, y i ∈ Ioo (0:ℝ) 1) ∧
      OnInterval k (Icc 0 1) x y ∧
        (productPoly x).coeff (k+2) < (productPoly y).coeff (k+2) := by
  obtain ⟨x,y,hx,hy,hs,hc⟩ := positive_counter hk hn
  obtain ⟨c,hc',h₁,h₂⟩ := shrink_positive x y hx hy zero_lt_one
  have hI : ∃ a b : ℝ, a ∈ Icc 0 1 ∧ b ∈ Icc 0 1 ∧ a < b :=
    ⟨0,1,left_mem_Icc.mpr zero_le_one,right_mem_Icc.mpr zero_le_one,zero_lt_one⟩
  refine ⟨_,_,h₁,h₂,to_tests hk ordConnected_Icc hI
    (fun i => Ioo_subset_Icc_self (h₁ i)) (fun i => Ioo_subset_Icc_self (h₂ i))
    (hs.rescale _ hc'),?_⟩
  have he (z : Fin n → ℝ) :
      (productPoly (rescale 0 c z)).coeff (k+2) = (productPoly z).coeff (k+2) * c^(k+2) := by
    have e : rescale 0 c z = fun i => c * z i := by funext i; rw [rescale,add_zero]
    rw [e,scaled_poly,comp_C_mul_X_coeff]
  rw [he,he]
  rw [coeff_sub,sub_neg] at hc
  exact mul_lt_mul_of_pos_right hc (pow_pos hc' _)

end Brady.Threshold.Intervals
end
end

/- 55   WholeLineNewton -/

section

/-!
# The first possible coefficient difference

After the first k power sums agree, Newton's identity reduces the
coefficient difference of order k+1 to the signed moment difference
divided by k+1. The monomial test gives its sign.
-/

noncomputable section
namespace Brady.Threshold.Intervals.WholeLine
open Polynomial Finset

variable {n k : ℕ} {x y : Fin n → ℝ}

lemma skipped_difference (he : Moments k x y) (j : ℕ) (hj : j ≤ k)
    (r : ℕ) (hr : r+j = k+1) :
    (∑ i, x i ^ r * (Small.skipped x i).coeff j) -
        (∑ i, y i ^ r * (Small.skipped y i).coeff j) =
      (-1:ℝ)^j * ((∑ i, x i ^ (k+1)) - ∑ i, y i ^ (k+1)) := by
  induction j generalizing r with
  | zero =>
    rw [Nat.add_zero] at hr
    simp only [hr,Small.skipped_zero,mul_one,pow_zero,one_mul]
  | succ j ih =>
    have aux (z : Fin n → ℝ) :
        (∑ i, z i ^ r * (Small.skipped z i).coeff (j+1)) =
          (∑ i, z i ^ r) * (productPoly z).coeff (j+1) -
            (∑ i, z i ^ (r+1) * (Small.skipped z i).coeff j) := by
      simp only [Small.skipped_step z _ j,mul_sub,pow_succ,mul_assoc,
        Finset.sum_sub_distrib,Finset.sum_mul]
    have h := ih (by omega) (r+1) (by omega)
    rw [aux,aux,he r (by omega),Small.coeff_match he _ hj,
      sub_sub_sub_cancel_left,pow_succ,mul_neg_one,neg_mul,← h,neg_sub]

lemma newton (he : Moments k x y) :
    (productPoly x - productPoly y).coeff (k+1) * ((k+1:ℕ):ℝ) =
      (-1:ℝ)^k * ((∑ i, x i ^ (k+1)) - ∑ i, y i ^ (k+1)) := by
  rw [coeff_sub,sub_mul,Small.derivative_coeff,Small.derivative_coeff]
  simpa only [pow_one] using skipped_difference he k le_rfl 1 (by omega)

lemma power_test (r : ℕ) (t : ℝ) :
    0 ≤ iteratedDeriv r (fun u : ℝ => u^r) t := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hd : deriv (fun u : ℝ => u^(r+1)) = fun u => ((r+1:ℕ):ℝ) * u^r := by
      funext u
      simpa only [Nat.add_sub_cancel] using (hasDerivAt_pow (r+1) u).deriv
    have hc : ContDiff ℝ r (fun u : ℝ => u^r) := contDiff_id.pow r
    rw [iteratedDeriv_succ',hd,iteratedDeriv_const_mul hc.contDiffAt]
    exact mul_nonneg (Nat.cast_nonneg _) ih

lemma next_nonneg (hk : 3 ≤ k) {I : Set ℝ} (h : OnInterval k I x y) :
    0 ≤ (productPoly x - productPoly y).coeff (k+1) := by
  have hf : ContDiff ℝ (k+1:ℕ) (fun u : ℝ => u^(k+1)) := contDiff_id.pow _
  have ht := h _ hf.continuous.continuousOn hf.contDiffOn (fun t _ => power_test _ t)
  apply nonneg_of_mul_nonneg_left _ (Nat.cast_pos.mpr (Nat.succ_pos k) : 0 < ((k+1:ℕ):ℝ))
  rw [newton (of_tests hk h).1,mul_sub]
  exact sub_nonneg.mpr ht

end Brady.Threshold.Intervals.WholeLine
end
end

/- 56   WholeLineFunctional -/

section

/-!
# Nonnegative tests on the entire real line

With the other entries fixed, varying a single list entry over the real
line produces a nonnegative affine function. Its slope is zero. Repeating
with the remaining entries forces every coefficient above the first
available one to disappear from the functional.
-/

noncomputable section
namespace Brady.Threshold.Intervals.WholeLine
open Polynomial Finset

variable {k n d p : ℕ} {L : ℝ[X] →ₗ[ℝ] ℝ}

lemma slope_zero (a b : ℝ) (h : ∀ t : ℝ, 0 ≤ a+t*b) : b = 0 := by
  by_contra hb
  have ht := h ((-a-1)/b)
  rw [div_mul_cancel₀ _ hb] at ht
  linarith

lemma pad_test (z : Fin d → ℝ) (t : ℝ) (p : ℕ) (L : ℝ[X] →ₗ[ℝ] ℝ) :
    L (X^p * productPoly (padded z t)) =
      L (X^p * productPoly z) + t * L (X^(p+1) * productPoly z) := by
  have hp : X^p * productPoly (padded z t) =
      X^p * productPoly z + t • (X^(p+1) * productPoly z) := by
    rw [product_pad,smul_eq_C_mul,pow_succ]
    ring
  rw [hp,map_add,L.map_smul,smul_eq_mul]

lemma zero_list (d : ℕ) : productPoly (fun _ : Fin d => (0:ℝ)) = 1 := by
  simp [productPoly]

lemma higher_zero (h : ∀ z : Fin d → ℝ, 0 ≤ L (X^p * productPoly z))
    (j : ℕ) (hj : p < j) (hl : j ≤ p+d) : L (X^j) = 0 := by
  induction d generalizing p with
  | zero => omega
  | succ d ih =>
    have hs (z : Fin d → ℝ) : L (X^(p+1) * productPoly z) = 0 := by
      apply slope_zero (L (X^p * productPoly z))
      intro t
      rw [← pad_test]
      exact h _
    rcases eq_or_lt_of_le (show p+1 ≤ j by omega) with he|he
    · rw [← he]
      simpa only [zero_list,mul_one] using hs (fun _ => 0)
    · exact ih (fun z => (hs z).ge) he (by omega)

lemma functional (hL : TestsOn k n Set.univ L) {P : ℝ[X]} (hd : P.natDegree ≤ n)
    (hl : ∀ j ≤ k, P.coeff j = 0) (hn : 0 ≤ P.coeff (k+1)) : 0 ≤ L P := by
  have hg (z : Fin (n-(k+1)) → ℝ) : 0 ≤ L (X^(k+1) * productPoly z) :=
    hL z (fun _ => Set.mem_univ _)
  have h₀ : 0 ≤ L (X^(k+1)) := by
    simpa only [zero_list,mul_one] using hg (fun _ => 0)
  rw [P.as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le hd),map_sum]
  refine Finset.sum_nonneg fun j hj => ?_
  rw [← smul_eq_C_mul,L.map_smul,smul_eq_mul]
  rcases lt_trichotomy j (k+1) with h|rfl|h
  · rw [hl j (by omega),zero_mul]
  · exact mul_nonneg hn h₀
  · have hj' := mem_range.mp hj
    rw [higher_zero hg j h (by omega),mul_zero]

end Brady.Threshold.Intervals.WholeLine
end
end

/- 57   WholeLine -/

section

/-!
# The comparison on the whole real line
-/

noncomputable section
namespace Brady.Threshold.Intervals
open Polynomial

theorem whole {k n : ℕ} (hk : 3 ≤ k) : ComparisonOn k n (Set.univ : Set ℝ) := by
  intro x y _ _ h L hL
  apply sub_nonneg.mp
  rw [← map_sub]
  exact WholeLine.functional hL
    ((natDegree_sub_le _ _).trans (max_le (Small.product_degree x) (Small.product_degree y)))
    (Small.low_coeff (of_tests hk h).1) (WholeLine.next_nonneg hk h)

end Brady.Threshold.Intervals
end
end

/- 58   Bernoulli -/

section

/-!
# Poisson binomial tests

The success set has a product weight. Its cardinality has the Poisson
binomial law when the parameters are probabilities. The binomial moment
identity is polynomial and therefore holds for all real parameters.
-/

noncomputable section
namespace Brady.Threshold
open Finset Polynomial

variable {n : ℕ}

def bernoulliWeight (x : Fin n → ℝ) (S : Finset (Fin n)) : ℝ :=
  (∏ i ∈ S, x i) * ∏ i ∈ univ \ S, (1-x i)

def bernoulliMean (x : Fin n → ℝ) (g : ℕ → ℝ) : ℝ :=
  ∑ S ∈ univ.powerset, bernoulliWeight x S * g S.card

def binomialTest (d j : ℕ) : ℝ := j.choose d

lemma bernoulliWeight_nonneg {x : Fin n → ℝ} (hx : Inside 0 1 x) (S : Finset (Fin n)) :
    0 ≤ bernoulliWeight x S :=
  mul_nonneg (prod_nonneg fun i _ => (hx i).1)
    (prod_nonneg fun i _ => sub_nonneg.mpr (hx i).2)

lemma bernoulliWeight_sum (x : Fin n → ℝ) :
    (∑ S ∈ univ.powerset, bernoulliWeight x S) = 1 := by
  unfold bernoulliWeight
  rw [← Finset.prod_add x (fun i => 1-x i)]
  simp

theorem bernoulli_choose (x : Fin n → ℝ) (d : ℕ) :
    bernoulliMean x (binomialTest d) = (productPoly x).coeff d := by
  have h (i : Fin n) : 1 + C (x i) * X = C (x i) * (1+X) + C (1-x i) := by
    rw [map_sub,map_one,mul_add,mul_one]
    abel
  simp only [productPoly,h]
  rw [Finset.prod_add (fun i => C (x i)*(1+X)) (fun i => C (1-x i)),finset_sum_coeff]
  refine sum_congr rfl fun S _ => ?_
  rw [prod_mul_distrib,prod_const,mul_right_comm,← map_prod,← map_prod,← map_mul,
    coeff_C_mul,coeff_one_add_X_pow]
  rfl

lemma binomial_step (d : ℕ) : fwdDiff 1 (binomialTest (d+1)) = binomialTest d := by
  funext j
  simp only [fwdDiff,binomialTest,Nat.choose_succ_succ',Nat.cast_add,add_sub_cancel_right]

theorem binomial_diff (k j : ℕ) :
    (fwdDiff 1)^[k+1] (binomialTest (k+2)) j = (j:ℝ) := by
  induction k with
  | zero => simp [binomial_step,binomialTest]
  | succ k ih => rwa [Function.iterate_succ_apply,binomial_step]

end Brady.Threshold
end
end

/- 59   FullRange -/

section

/-!
# The full interval classification and a binomial moment reversal
-/

noncomputable section
namespace Brady.Threshold
open Set Polynomial

theorem all_intervals {k n : ℕ} {I : Set ℝ} (hk : 3 ≤ k) (hi : I.OrdConnected) :
    ComparisonOn k n I ↔ n ≤ k+2 ∨ I = univ ∨ I.Subsingleton := by
  by_cases he : I = univ
  · rw [he]
    exact iff_of_true (Intervals.whole hk) (Or.inr (Or.inl rfl))
  by_cases hs : I.Subsingleton
  · refine iff_of_true ?_ (Or.inr (Or.inr hs))
    intro x y hx hy _ _ _
    rw [show x = y from funext fun i => hs (hx i) (hy i)]
  have hab : ∃ a b, a ∈ I ∧ b ∈ I ∧ a < b := by
    unfold Set.Subsingleton at hs
    push_neg at hs
    obtain ⟨a,ha,b,hb,hab⟩ := hs
    rcases hab.lt_or_gt with h|h
    · exact ⟨a,b,ha,hb,h⟩
    · exact ⟨b,a,hb,ha,h⟩
  simp only [Intervals.proper_iff hk hi hab he,he,hs,or_false]

/-- The signed derivative tests in Question 1, with arbitrary interval
and arbitrary real linear functionals. Only degrees through n matter. -/
theorem schubr_interval {k n : ℕ} {I : Set ℝ} (hk : 3 ≤ k) (hi : I.OrdConnected)
    (hab : ∃ a b, a ∈ I ∧ b ∈ I ∧ a < b) :
    (∀ x y : Fin n → ℝ, (∀ i, x i ∈ I) → (∀ i, y i ∈ I) →
      (∀ f : ℝ → ℝ, ContinuousOn f I → ContDiffOn ℝ (k+1 : ℕ) f (interior I) →
        (∀ u ∈ interior I, 0 ≤ iteratedDeriv (k+1) f u) →
        (-1:ℝ)^k * (∑ i, f (y i)) ≤ (-1:ℝ)^k * (∑ i, f (x i))) →
      ∀ L : ℝ[X] →ₗ[ℝ] ℝ, (∀ z : Fin (n-(k+1)) → ℝ, (∀ i, z i ∈ I) →
        0 ≤ L (X^(k+1) * ∏ i, (1 + C (z i) * X))) →
        L (∏ i, (1 + C (y i) * X)) ≤ L (∏ i, (1 + C (x i) * X))) ↔ n ≤ k+2 ∨ I = univ := by
  obtain ⟨a,b,ha,hb,hab⟩ := hab
  have hs : ¬I.Subsingleton := fun h => hab.ne (h ha hb)
  change ComparisonOn k n I ↔ _
  rw [all_intervals hk hi,or_iff_left hs]

/-- Even a single binomial moment of the Bernoulli sum reverses the
comparison at every larger length, with strictly interior parameters. -/
theorem binomial_reversal {k n : ℕ} (hk : 3 ≤ k) (hn : k+3 ≤ n) :
    ∃ x y : Fin n → ℝ, (∀ i, x i ∈ Ioo (0:ℝ) 1) ∧ (∀ i, y i ∈ Ioo (0:ℝ) 1) ∧
      Moments k x y ∧ OnInterval k (Icc 0 1) x y ∧
      (∀ j : ℕ, (fwdDiff 1)^[k+1] (binomialTest (k+2)) j = (j:ℝ)) ∧
      bernoulliMean x (binomialTest (k+2)) < bernoulliMean y (binomialTest (k+2)) := by
  obtain ⟨x,y,hx,hy,h,hlt⟩ := Intervals.unit_reversal hk hn
  refine ⟨x,y,hx,hy,(Intervals.of_tests hk h).1,h,binomial_diff k,?_⟩
  rw [bernoulli_choose,bernoulli_choose]
  exact hlt

end Brady.Threshold
end

#print axioms Brady.Threshold.all_intervals
#print axioms Brady.Threshold.schubr_interval
#print axioms Brady.Threshold.binomial_reversal
end

#print axioms Brady.first_iff
#print axioms Brady.convex_iff
#print axioms Brady.HigherOrder.sum_le_of_monotone_deriv
#print axioms Brady.classical_iff
#print axioms Brady.make_blocks
#print axioms Brady.Kernel.point_tn
#print axioms Brady.kernel_tn
#print axioms Brady.hasMove
#print axioms Brady.higher_intermediate
#print axioms Brady.Threshold.small
#print axioms Brady.Threshold.annihilate
#print axioms Brady.Threshold.positive_near
#print axioms Brady.Threshold.raw_failure
#print axioms Brady.Threshold.root_path
#print axioms Brady.Threshold.base_nodes
#print axioms Brady.Threshold.Small.coeff_match
#print axioms Brady.Threshold.Reversal.fails
#print axioms Brady.Threshold.Nodes.six_begin
#print axioms Brady.Threshold.Nodes.lift
#print axioms Brady.Threshold.project_nodes
#print axioms Brady.Threshold.positive_witness
#print axioms Brady.Threshold.Intervals.proper_failure
#print axioms Brady.Threshold.Intervals.short
#print axioms Brady.Threshold.Intervals.whole
#print axioms Brady.Threshold.Intervals.unit_reversal
#print axioms Brady.Threshold.bernoulli_choose
#print axioms Brady.Threshold.binomial_diff
#print axioms Brady.Threshold.bernoulliWeight_nonneg
#print axioms Brady.Threshold.bernoulliWeight_sum
