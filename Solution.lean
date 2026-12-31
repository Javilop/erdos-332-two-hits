/-
D_A and HasBoundedGaps follow FormalConjectures/ErdosProblems/332.lean at
dcfa7ca3db5d975578c930a07ceb4fe03eaa857f. Apache License 2.0.
Copyright 2025 The Formal Conjectures Authors.
Copyright 2026 Javi Lopez. Developed with OpenAI Codex (Astra).
-/
module
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Set.Finite.Lattice
public import Mathlib.Order.Bounds.Lattice
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Data.Set.Card
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Nat.Pairing
public import Mathlib.Tactic.Choose
public import Mathlib.Data.Fintype.Order

/-!
# An exact two-hit test for recurring differences

One existential parameter followed by finite samples in the ternary
integers with digits zero or one. The test characterizes all inputs.
The sample size is optimal against countable lists of sound two-hit
rules. We also include the earlier sufficient condition on unfiltered
samples under its own name, uniformCondition.
-/

@[expose] public section
namespace Erdos332
open Set
open scoped Classical
noncomputable section
set_option autoImplicit false

noncomputable def D_A (A : Set ℕ) : Set ℤ :=
  { d : ℤ | Set.Infinite { (a, b) : ℕ × ℕ | a ∈ A ∧ b ∈ A ∧ (a : ℤ) - (b : ℤ) = d } }

def HasBoundedGaps (S : Set ℤ) : Prop :=
  ∃ M : ℕ, M > 0 ∧ ∀ z : ℤ, ∃ s ∈ S, z ≤ s ∧ s < z + (M : ℤ)

/-- Exactly one natural parameter is chosen before the samples.
The displayed condition contains only arithmetic and positive tests on entries of A. -/
def erdos_332.answer (A : Set ℕ) : Prop :=
  ∃ M : ℕ, 0 < M ∧ ∀ F : Set ℕ, F.Finite → F.ncard ≤ 2*M →
    (∀ x ∈ F, ∃ E : Finset ℕ, x = ∑ i ∈ E, (3:ℕ)^i) →
    (∃ d : ℕ, 0 < d ∧ ∀ i < M, ∃ x ∈ F, x+(d+i) ∈ F) →
    ∃ t : ℕ, ∃ x ∈ F, ∃ y ∈ F, x < y ∧ t+x ∈ A ∧ t+y ∈ A

/-- A single size H, with a possibly different shift for every sample.
The test uses only memberships, never the set of recurring differences. -/
def uniformCondition (A : Set ℕ) : Prop :=
  ∃ H ≥ 2, ∀ F : Set ℕ, F.Finite → F.ncard = H →
    (∀ x ∈ F, ∃ E : Finset ℕ, x = ∑ i ∈ E, (3:ℕ)^i) →
    ∃ t : ℕ, ∃ x ∈ F, ∃ y ∈ F, x < y ∧ t+x ∈ A ∧ t+y ∈ A

def BanachZero (A : Set ℕ) : Prop :=
  ∀ K : ℕ, ∃ L : ℕ, ∀ N ≥ L, ∀ z : ℕ, K * (A ∩ Ico z (z + N)).ncard ≤ N

namespace Probe

def C : Set ℕ := {x | ∃ E : Finset ℕ, x = ∑ i ∈ E, (3:ℕ)^i}

def eligible (M : ℕ) (F : Set ℕ) :=
  F.Finite ∧ F ⊆ C ∧ F.ncard ≤ 2*M ∧ ∃ d : ℕ, 0 < d ∧
    ∀ i < M, ∃ x ∈ F, x+(d+i) ∈ F

end Probe
open Probe

def witnesses (A : Set ℕ) (d : ℤ) : Set (ℕ × ℕ) :=
  {p | p.1 ∈ A ∧ p.2 ∈ A ∧ (p.1 : ℤ) - p.2 = d}

theorem mem_iff (A : Set ℕ) (d : ℤ) :
    d ∈ D_A A ↔ ∀ N : ℕ, ∃ a b : ℕ, a ∈ A ∧ b ∈ A ∧ N ≤ a ∧ N ≤ b ∧ (a : ℤ) - b = d := by
  change (witnesses A d).Infinite ↔ _
  constructor
  · intro h N
    obtain ⟨⟨a,b⟩,hp,hout⟩ := h.exists_notMem_finite
      ((finite_Iic (N + d.natAbs)).prod (finite_Iic (N + d.natAbs)))
    change ¬ (a ≤ N + d.natAbs ∧ b ≤ N + d.natAbs) at hout
    change a ∈ A ∧ b ∈ A ∧ (a : ℤ) - b = d at hp
    exact ⟨a,b,hp.1,hp.2.1,by omega,by omega,hp.2.2⟩
  · intro h hfin
    obtain ⟨B,hB⟩ := (hfin.image Prod.fst).bddAbove
    obtain ⟨a,b,ha,hb,hN,_,hd⟩ := h (B+1)
    have : a ≤ B := hB ⟨(a,b),⟨ha,hb,hd⟩,rfl⟩
    omega

abbrev Tape := ℕ → Bool
abbrev MatrixBits := ℕ × ℕ → Bool
def ones (x : Tape) : Set ℕ := {a | x a = true}

def loc (i : ℕ) := Nat.unpair (Nat.unpair i).1
def mulIdx (i : ℕ) := (Nat.unpair i).2
def encode (m n r : ℕ) := Nat.pair (Nat.pair m n) r
@[simp] theorem loc_encode (m n r : ℕ) : loc (encode m n r) = (m,n) := by
  simp [loc,encode]
@[simp] theorem mul_encode (m n r : ℕ) : mulIdx (encode m n r) = r := by
  simp [mulIdx,encode]
theorem enc_loc (i : ℕ) : encode (loc i).1 (loc i).2 (mulIdx i) = i := by
  simp [encode,loc,mulIdx]

def width (i : ℕ) := 2 ^ (loc i).1 * (mulIdx i + 1)
def start (p : ℕ → ℕ) : ℕ → ℕ
  | 0 => p 0 + 1
  | i + 1 => start p i + width i + i + 1 + p (i+1)
def slot (p : ℕ → ℕ) (i a : ℕ) : Prop :=
  a = start p i ∨ a = start p i + width i

theorem start_ge (p : ℕ → ℕ) (i : ℕ) : i ≤ start p i ∧ p i ≤ start p i := by
  cases i <;> simp only [start] <;> omega

theorem start_mono (p : ℕ → ℕ) : StrictMono (start p) := by
  apply strictMono_nat_of_lt_succ
  intro i
  rw [start]
  omega

theorem separate {p : ℕ → ℕ} {a b i j : ℕ} (h : i < j)
    (hi : slot p i a) (hj : slot p j b) : a + i < b := by
  have H := (start_mono p).monotone (show i + 1 ≤ j from h)
  rw [start] at H
  unfold slot at hi hj
  omega

theorem unique_slot {p : ℕ → ℕ} {a i j : ℕ}
    (hi : slot p i a) (hj : slot p j a) : i = j := by
  rcases lt_trichotomy i j with h|h|h
  · have := separate h hi hj
    omega
  · exact h
  · have := separate h hj hi
    omega

def live (x : MatrixBits) (i : ℕ) : Prop :=
  mulIdx i ≤ (loc i).2 ∧ x (loc i) = true

def output (p : ℕ → ℕ) (x : MatrixBits) : Tape :=
  fun a => decide (∃ i : ℕ, slot p i a ∧ live x i)

theorem mem_out {p : ℕ → ℕ} {x : MatrixBits} {a : ℕ} :
    a ∈ ones (output p x) ↔ ∃ i : ℕ, slot p i a ∧ live x i := by
  simp [ones,output]

theorem high_index {p : ℕ → ℕ} {i a K : ℕ} (h : slot p i a) (hk : start p K ≤ a) :
    K ≤ i := by
  by_contra! hlt
  have := separate hlt h (show slot p K (start p K) from Or.inl rfl)
  omega

theorem zero_mem {A : Set ℕ} {d : ℤ} (h : d ∈ D_A A) : (0 : ℤ) ∈ D_A A := by
  apply (mem_iff _ _).mpr
  intro N
  obtain ⟨a,_,ha,_,hN,_,_⟩ := (mem_iff _ _).mp h N
  exact ⟨a,a,ha,ha,hN,hN,sub_self _⟩

/-- One slot code plus a bit identifying the endpoint gives an injection. -/
private theorem count_slots {A : Set ℕ} (p : ℕ → ℕ) (B : ℕ) (code : ℕ → ℕ → ℕ)
    (hs : ∀ a ∈ A, ∃ i, slot p i a)
    (hb : ∀ a ∈ A, ∀ i, slot p i a → 2 * code i a + 1 < B)
    (hc : ∀ a ∈ A, ∀ b ∈ A, ∀ i j, slot p i a → slot p j b →
      code i a = code j b → i = j) :
    A.ncard ≤ B := by
  choose! idx hi using hs
  let f (a : ℕ) := 2 * code (idx a) a + if a = start p (idx a) then 0 else 1
  have hf : ∀ a ∈ A, f a ∈ Iio B := by
    intro a ha
    have := hb a ha (idx a) (hi a ha)
    simp only [mem_Iio, f]
    split <;> omega
  have hinj : InjOn f A := by
    intro a ha b hb' he
    have sa := hi a ha
    have sb := hi b hb'
    simp only [f] at he
    have hcode : code (idx a) a = code (idx b) b := by
      split_ifs at he <;> omega
    have hij := hc a ha b hb' (idx a) (idx b) sa sb hcode
    rw [hcode, hij] at he
    rw [hij] at sa
    unfold slot at sa sb
    split_ifs at he <;> omega
  have h := ncard_le_ncard_of_injOn f hf hinj (finite_Iio B)
  rwa [← Finset.coe_Iio, ncard_coe_finset, Nat.card_Iio] at h

/-- Small indices are recorded exactly. For indices at least t, an interval
of length t can meet only one slot, so the interval number suffices. -/
private def blockCode (t z i a : ℕ) : ℕ :=
  if i < t then i else t + (a - z) / t

private theorem blockCode_unique {p : ℕ → ℕ} {a b i j t z : ℕ}
    (ht : 0 < t) (ha : z ≤ a) (hb : z ≤ b)
    (sa : slot p i a) (sb : slot p j b)
    (he : blockCode t z i a = blockCode t z j b) : i = j := by
  unfold blockCode at he
  split_ifs at he with hi hj hj
  · exact he
  · have : t ≤ i := he.symm ▸ Nat.le_add_right _ _
    omega
  · have : t ≤ j := he ▸ Nat.le_add_right _ _
    omega
  · have eq := Nat.add_left_cancel he
    have a₁ := Nat.div_mul_le_self (a - z) t
    have a₂ := Nat.lt_div_mul_add (a := a - z) ht
    have b₁ := Nat.div_mul_le_self (b - z) t
    have b₂ := Nat.lt_div_mul_add (a := b - z) ht
    rw [eq] at a₁ a₂
    rcases lt_trichotomy i j with hij | hij | hij
    · have := separate hij sa sb
      omega
    · exact hij
    · have := separate hij sb sa
      omega

theorem output_interval_bound (p : ℕ → ℕ) (x : MatrixBits) (t z N : ℕ) (ht : 0 < t) :
    (ones (output p x) ∩ Ico z (z + N)).ncard ≤ 2 * (t + N / t + 1) := by
  apply count_slots p _ (blockCode t z)
  · intro a ha
    obtain ⟨i,hi,_⟩ := mem_out.mp ha.1
    exact ⟨i,hi⟩
  · intro a ha i _
    have hz := mem_Ico.mp ha.2
    have hd := Nat.div_le_div_right (c := t) (show a - z ≤ N by omega)
    have := Nat.zero_le (N / t)
    unfold blockCode
    split <;> omega
  · intro a ha b hb i j sa sb he
    exact blockCode_unique ht (mem_Ico.mp ha.2).1 (mem_Ico.mp hb.2).1 sa sb he

/-- The same interval bound works simultaneously for every input and padding. -/
theorem output_banachZero (p : ℕ → ℕ) (x : MatrixBits) :
    BanachZero (ones (output p x)) := by
  intro K
  let t := 4 * K + 1
  have ht : 0 < t := by unfold t; omega
  refine ⟨4 * K * (t + 1), ?_⟩
  intro N hN z
  apply le_trans (Nat.mul_le_mul_left K (output_interval_bound p x t z N ht))
  have hd : 4 * K * (N / t) ≤ N :=
    (Nat.mul_le_mul_right _ (show 4 * K ≤ t by unfold t; omega)).trans (Nat.mul_div_le N t)
  rw [Nat.mul_assoc 4 K] at hN hd
  rw [Nat.mul_left_comm K 2, show t + N / t + 1 = t + 1 + N / t by omega, Nat.mul_add K]
  omega

/-- If a finite sample never scores twice, the map (x,a) ↦ a-x
is injective on the interior strip. This gives a finite density bound. -/
theorem missed_sample (A F : Set ℕ) (_hf : F.Finite) (M : ℕ) (hm : ∀ x ∈ F, x ≤ M)
    (miss : ¬∃ t : ℕ, ∃ x ∈ F, ∃ y ∈ F, x < y ∧ t+x ∈ A ∧ t+y ∈ A)
    (N z : ℕ) :
    F.ncard * (A ∩ Ico z (z+N)).ncard ≤ N + F.ncard * M := by
  let L := A ∩ Ico (z+M) (z+N)
  let f (p : ℕ × ℕ) := p.2 - p.1
  have maps : ∀ p ∈ F ×ˢ L, f p ∈ Ico z (z+N) := by
    rintro ⟨x,a⟩ ⟨hx, _, lo, hi⟩
    change x ∈ F at hx
    change z + M ≤ a at lo
    change a < z+N at hi
    have := hm x hx
    change z ≤ a-x ∧ a-x < z+N
    omega
  have inj : InjOn f (F ×ˢ L) := by
    rintro ⟨x,a⟩ ⟨hx,ha,la,_⟩ ⟨y,b⟩ ⟨hy,hb,lb,_⟩ he
    change x ∈ F at hx
    change y ∈ F at hy
    change a ∈ A at ha
    change b ∈ A at hb
    change z + M ≤ a at la
    change z + M ≤ b at lb
    change a-x = b-y at he
    have xm := hm x hx
    have ym := hm y hy
    have qa : a-x+x = a := by omega
    have qb : a-x+y = b := by omega
    rcases lt_trichotomy x y with h|h|h
    · exact (miss ⟨a-x,x,hx,y,hy,h,qa.symm ▸ ha,qb.symm ▸ hb⟩).elim
    · have h' : a = b := by omega
      exact Prod.ext h h'
    · exact (miss ⟨a-x,y,hy,x,hx,h,qb.symm ▸ hb,qa.symm ▸ ha⟩).elim
  have ub := ncard_le_ncard_of_injOn f maps inj (finite_Ico _ _)
  rw [ncard_prod, ← Finset.coe_Ico, ncard_coe_finset, Nat.card_Ico, Nat.add_sub_cancel_left] at ub
  have sub : A ∩ Ico z (z+N) ⊆ L ∪ Ico z (z+M) := by
    rintro x ⟨h,lo,hi⟩
    rcases le_or_gt (z+M) x with p|p
    · exact Or.inl ⟨h,p,hi⟩
    · exact Or.inr ⟨lo,p⟩
  have fl : L.Finite := (finite_Ico _ _).subset inter_subset_right
  have bd := (ncard_le_ncard sub (fl.union (finite_Ico _ _))).trans (ncard_union_le _ _)
  rw [← Finset.coe_Ico z (z+M), ncard_coe_finset, Nat.card_Ico, Nat.add_sub_cancel_left] at bd
  have tail := Nat.mul_le_mul_left F.ncard bd
  rw [Nat.mul_add] at tail
  exact tail.trans (Nat.add_le_add_right ub _)
/-- A fixed size suffices for *every* sample if the upper Banach density is positive. -/
theorem density_lift (A : Set ℕ) (hd : ¬BanachZero A) :
    ∃ H ≥ 2, ∀ F : Set ℕ, F.Finite → F.ncard = H →
      ∃ t : ℕ, ∃ x ∈ F, ∃ y ∈ F, x < y ∧ t+x ∈ A ∧ t+y ∈ A := by
  unfold BanachZero at hd
  push Not at hd
  obtain ⟨K,hK⟩ := hd
  refine ⟨2*(K+1),by omega,?_⟩
  intro F hf hc
  by_contra miss
  obtain ⟨M,hm⟩ := hf.bddAbove
  obtain ⟨N,hn,z,hz⟩ := hK (F.ncard * M)
  have bd := missed_sample A F hf M (fun _ hx => hm hx) miss N z
  rw [hc, Nat.mul_assoc,Nat.add_mul,one_mul] at bd
  rw [hc] at hn
  omega

theorem positive_passes (A : Set ℕ) (hd : ¬BanachZero A) : uniformCondition A := by
  obtain ⟨H,hh,h⟩ := density_lift A hd
  exact ⟨H,hh,fun F hf hc _ => h F hf hc⟩

namespace Patch

def fan (p : ℕ) : ℕ → Set ℕ
  | 0 => {0}
  | n+1 => {a | ∃ b ∈ fan p n, a = b ∨ (p ≤ n ∧ a = 3^n+b)}

theorem startFan (p n : ℕ) : 0 ∈ fan p n := by
  induction n with
  | zero => simp [fan]
  | succ n ih => exact ⟨0,ih,Or.inl rfl⟩

theorem shortFan {p n x : ℕ} (h : x ∈ fan p n) : 2*x < 3^n := by
  induction n generalizing x with
  | zero => simp [fan] at h; simp [h]
  | succ n ih =>
    obtain ⟨y,hy,rfl | ⟨_,rfl⟩⟩ := h <;> rw [pow_succ] <;> have := ih hy <;> omega

theorem noFan {p n x : ℕ} (hle : n ≤ p) (h : x ∈ fan p n) : x = 0 := by
  induction n generalizing x with
  | zero => simpa [fan] using h
  | succ n ih =>
    obtain ⟨y,hy,rfl | ⟨_,rfl⟩⟩ := h
    · exact ih (by omega) hy
    · omega

theorem divFan {p n x : ℕ} (h : x ∈ fan p n) : 3^p ∣ x := by
  induction n generalizing x with
  | zero => simp [fan] at h; simp [h]
  | succ n ih =>
    obtain ⟨y,hy,rfl | ⟨hpn,rfl⟩⟩ := h
    · exact ih hy
    · exact Nat.dvd_add (pow_dvd_pow _ hpn) (ih hy)

/-- Replacing all digits below k leaves a legal block with the very
same upper digits. -/
theorem splitFan {p k n : ℕ} (hkn : k ≤ n) (x : ℕ) :
    x ∈ fan p n ↔ ∃ z ∈ fan (max p k) n, ∃ l ∈ fan p k, x = z+l := by
  induction n, hkn using Nat.le_induction generalizing x with
  | base =>
    constructor
    · exact fun h => ⟨0,startFan _ _,x,h,by omega⟩
    · rintro ⟨z,hz,l,hl,rfl⟩
      rwa [noFan (le_max_right _ _) hz,zero_add]
  | succ n hn ih =>
    constructor
    · rintro ⟨b,hb,hb'⟩
      obtain ⟨z,hz,l,hl,rfl⟩ := (ih b).mp hb
      rcases hb' with rfl | ⟨hp,rfl⟩
      · exact ⟨z,⟨z,hz,Or.inl rfl⟩,l,hl,rfl⟩
      · exact ⟨3^n+z,⟨z,hz,Or.inr ⟨max_le hp hn,rfl⟩⟩,l,hl,by omega⟩
    · rintro ⟨z,⟨b,hb,rfl | ⟨hp,rfl⟩⟩,l,hl,rfl⟩
      · exact ⟨z+l,(ih _).mpr ⟨z,hb,l,hl,rfl⟩,Or.inl rfl⟩
      · exact ⟨b+l,(ih _).mpr ⟨b,hb,l,hl,rfl⟩,Or.inr ⟨by omega,by omega⟩⟩

/-- Balanced ternary without division. -/
theorem realize {p n : ℕ} (hpn : p ≤ n) (d : ℤ)
    (div : (3:ℤ)^p ∣ d) (lo : -(3:ℤ)^n < 2*d) (hi : 2*d < (3:ℤ)^n) :
    ∃ a ∈ fan p n, ∃ b ∈ fan p n, (a:ℤ) - b = d := by
  induction n, hpn using Nat.le_induction generalizing d with
  | base =>
    refine ⟨0,startFan _ _,0,startFan _ _,?_⟩
    have hu : d = 0 := by
      by_contra hn
      have ha := Int.natAbs_dvd_natAbs.mpr div
      have hb := Nat.le_of_dvd (Int.natAbs_pos.mpr hn) ha
      rw [Int.natAbs_pow] at hb
      have hc : (3:ℤ)^p ≤ (d.natAbs:ℤ) := by
        simpa [Int.natAbs_pow] using (Int.ofNat_le.mpr hb)
      omega
    simp [hu]
  | succ n hn ih =>
    rw [pow_succ] at lo hi
    have dv : (3:ℤ)^p ∣ (3:ℤ)^n := pow_dvd_pow _ hn
    by_cases h : 2*d < (3:ℤ)^n
    · by_cases g : -(3:ℤ)^n < 2*d
      · obtain ⟨a,ha,b,hb,he⟩ := ih _ div g h
        exact ⟨a,⟨a,ha,Or.inl rfl⟩,b,⟨b,hb,Or.inl rfl⟩,he⟩
      have odd : Odd ((3:ℤ)^n) := (show Odd (3:ℤ) from ⟨1,by decide⟩).pow
      obtain ⟨u,hu⟩ := odd
      obtain ⟨a,ha,b,hb,he⟩ := ih (d+3^n) (Int.dvd_add div dv) (by omega) (by omega)
      refine ⟨a,⟨a,ha,Or.inl rfl⟩,3^n+b,⟨b,hb,Or.inr ⟨hn,rfl⟩⟩,?_⟩
      push_cast
      omega
    · have odd : Odd ((3:ℤ)^n) := (show Odd (3:ℤ) from ⟨1,by decide⟩).pow
      obtain ⟨u,hu⟩ := odd
      obtain ⟨a,ha,b,hb,he⟩ := ih (d-3^n) (Int.dvd_sub div dv) (by omega) (by omega)
      refine ⟨3^n+a,⟨a,ha,Or.inr ⟨hn,rfl⟩⟩,b,⟨b,hb,Or.inl rfl⟩,?_⟩
      push_cast
      omega

def ternary : Set ℕ := {a | ∃ d, a ∈ fan 0 d}

theorem extendFan {x p n k : ℕ} (h : x ∈ fan p n) (hn : n ≤ k) : x ∈ fan 0 k := by
  induction k, hn using Nat.le_induction with
  | base =>
    induction n generalizing x with
    | zero => exact h
    | succ n ih =>
      obtain ⟨b,hb,hb'⟩ := h
      exact ⟨b,ih hb,hb'.imp_right fun hh => ⟨Nat.zero_le _,hh.2⟩⟩
  | succ k _ ih => exact ⟨x,ih,Or.inl rfl⟩

theorem mid {d x y z : ℕ} (hx : x ∈ fan 0 d) (hy : y ∈ fan 0 d)
    (hz : z ∈ fan 0 d) (he : x+z=2*y) : x = y := by
  induction d generalizing x y z with
  | zero => simp [fan] at hx hy; omega
  | succ d ih =>
    obtain ⟨a,ha,ha'⟩ := hx
    obtain ⟨b,hb,hb'⟩ := hy
    obtain ⟨c,hc,hc'⟩ := hz
    have := shortFan ha
    have := shortFan hb
    have := shortFan hc
    have hab := ih ha hb hc (by omega)
    omega

theorem no_three {A : Set ℕ} (ha : A ⊆ ternary) :
    ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, x+z=2*y → x=y := by
  intro x hx y hy z hz h
  obtain ⟨i,hi⟩ := ha hx
  obtain ⟨j,hj⟩ := ha hy
  obtain ⟨k,hk⟩ := ha hz
  exact mid (d := i+j+k) (extendFan hi (by omega)) (extendFan hj (by omega))
    (extendFan hk (by omega)) h

theorem fan_count (k : ℕ) : (fan 0 k).Finite ∧ (fan 0 k).ncard ≤ 2^k := by
  induction k with
  | zero => simp [fan]
  | succ k ih =>
    let S := fan 0 k
    let T := (fun n => 3^k+n) '' S
    have sub : fan 0 (k+1) ⊆ S ∪ T := by
      rintro x ⟨y,hy,rfl|⟨_,rfl⟩⟩
      · exact Or.inl hy
      · exact Or.inr ⟨_,hy,rfl⟩
    have hst : (S ∪ T).Finite := ih.1.union (ih.1.image _)
    have hcnt := (ncard_le_ncard sub hst).trans (ncard_union_le S T)
    have ht : T.ncard ≤ S.ncard := ncard_image_le ih.1
    have hs : S.ncard ≤ 2^k := ih.2
    exact ⟨hst.subset sub,by rw [pow_succ]; omega⟩

theorem residue {x : ℕ} (h : x ∈ ternary) (k : ℕ) : x % 3^k ∈ fan 0 k := by
  obtain ⟨d,hd⟩ := h
  have he := extendFan hd (Nat.le_add_right d k)
  obtain ⟨z,hz,l,hl,rfl⟩ := (splitFan (Nat.le_add_left k d) _).mp he
  have dv : 3^k ∣ z := by simpa using divFan hz
  obtain ⟨b,rfl⟩ := dv
  have hlt : l < 3^k := by have := shortFan hl; omega
  rwa [Nat.mul_add_mod,Nat.mod_eq_of_lt hlt]

theorem interval_count {A : Set ℕ} (ha : A ⊆ ternary) (k N z : ℕ) :
    (A ∩ Ico z (z+N)).ncard ≤ (N / 3^k + 1)*2^k := by
  let Q : ℕ := 3^k
  have hp : 0 < Q := Nat.pow_pos (by decide)
  let f (a : ℕ) := ((a-z)/Q,a%Q)
  have hf : ∀ a ∈ A ∩ Ico z (z+N), f a ∈ Iio (N/Q+1) ×ˢ fan 0 k := by
    rintro a ⟨h,_,hh⟩
    exact ⟨Nat.lt_succ_of_le (Nat.div_le_div_right (show a-z ≤ N by omega)),residue (ha h) _⟩
  have hinj : InjOn f (A ∩ Ico z (z+N)) := by
    intro a ha b hb he
    have ea := (mem_Ico.mp ha.2).1
    have eb := (mem_Ico.mp hb.2).1
    have eq1 : (a-z)/Q = (b-z)/Q := congrArg Prod.fst he
    have eq2 : a%Q = b%Q := congrArg Prod.snd he
    have h1 := Nat.div_add_mod (a-z) Q
    have h2 := Nat.div_add_mod (b-z) Q
    rw [eq1] at h1
    have h3 := Nat.mod_lt (a-z) hp
    have h4 := Nat.mod_lt (b-z) hp
    have h5 := Nat.div_add_mod a Q
    have h6 := Nat.div_add_mod b Q
    rw [eq2] at h5
    rcases lt_trichotomy (a/Q) (b/Q) with h|h|h
    · have h7 := Nat.mul_le_mul_left Q h
      rw [Nat.mul_succ] at h7
      omega
    · rw [h] at h5
      omega
    · have h7 := Nat.mul_le_mul_left Q h
      rw [Nat.mul_succ] at h7
      omega
  have h := ncard_le_ncard_of_injOn f hf hinj ((finite_Iio _).prod (fan_count k).1)
  rw [ncard_prod,← Finset.coe_Iio,ncard_coe_finset,Nat.card_Iio] at h
  exact h.trans (Nat.mul_le_mul_left _ (fan_count k).2)

theorem sparse {A : Set ℕ} (ha : A ⊆ ternary) : BanachZero A := by
  intro K
  let k := 2*(2*K)
  have gap : 2*K*2^k ≤ (3:ℕ)^k := by
    unfold k
    rw [Nat.pow_mul 2 2 (2*K),Nat.pow_mul 3 2 (2*K)]
    have hn : 2*K ≤ 2^(2*K) := (Nat.lt_pow_self (by decide)).le
    apply (Nat.mul_le_mul_right _ hn).trans
    rw [← mul_pow]
    exact Nat.pow_le_pow_left (by decide) _
  let Q : ℕ := 3^k
  refine ⟨Q,fun N hN z => ?_⟩
  have hlo : 1 ≤ N / Q := Nat.div_pos hN (Nat.pow_pos (by decide))
  have hhi : 2*K*2^k * (N/Q) ≤ N := (Nat.mul_le_mul_right _ gap).trans (Nat.mul_div_le _ _)
  apply (Nat.mul_le_mul_left K (interval_count ha k N z)).trans
  change K * ((N / Q + 1) * 2^k) ≤ N
  rw [Nat.mul_comm (N / Q + 1),← Nat.mul_assoc]
  apply le_trans (Nat.mul_le_mul_left (K*2^k) (show N/Q+1 ≤ 2*(N/Q) by omega))
  rwa [← Nat.mul_assoc,Nat.mul_comm (K*2^k),← Nat.mul_assoc]

def returns (f : ℕ → Prop) (p : ℕ → ℕ) (q : ℕ) : Prop :=
  ∀ N, ∃ d ≥ N, f d ∧ p d = q

def hits (A F : Set ℕ) (t : ℕ) := {x | x ∈ F ∧ t+x ∈ A}

def samples (A : Set ℕ) (f : ℕ → Prop) (p : ℕ → ℕ) (H J : ℕ) : Prop :=
  ∀ d, f d → ∀ F ⊆ fan (p d) d, F.ncard = H → ∃ t, J ≤ (hits A F t).ncard

def lateSamples (A : Set ℕ) (q H J : ℕ) : Prop :=
  ∀ m, ∀ F ⊆ fan q m, F.ncard = H → ∀ N, ∃ t ≥ N, J ≤ (hits A F t).ncard

theorem fan_finite (q n : ℕ) : (fan q n).Finite :=
  (finite_Iio (3^n)).subset (fun _ hx => mem_Iio.mpr (by have := shortFan hx; omega))

theorem fan_expand {q m n x : ℕ} (h : x ∈ fan q m) (hm : m ≤ n) : x ∈ fan q n := by
  induction n, hm using Nat.le_induction with
  | base => exact h
  | succ n _ ih => exact ⟨_,ih,Or.inl rfl⟩

def shift (a : ℕ) (F : Set ℕ) := (fun x => a + x) '' F

theorem shift_size (a : ℕ) (F : Set ℕ) : (shift a F).ncard = F.ncard :=
  ncard_image_of_injective _ (fun _ _ h => Nat.add_left_cancel h)

theorem sample_late {A : Set ℕ} {f : ℕ → Prop} {p : ℕ → ℕ} {q H J : ℕ}
    (h : samples A f p H J) (hr : returns f p q) : lateSamples A q H J := by
  intro m F hF he N
  obtain ⟨d,hd,hf,hq⟩ := hr (m+q+N+1)
  cases d with
  | zero => omega
  | succ d =>
    have sub : shift (3^d) F ⊆ fan (p (d+1)) (d+1) := by
      rw [hq]
      rintro _ ⟨x,hx,rfl⟩
      exact ⟨x,fan_expand (hF hx) (by omega),Or.inr ⟨by omega,rfl⟩⟩
    obtain ⟨t,ht⟩ := h _ hf _ sub ((shift_size _ _).trans he)
    have hsub : hits A (shift (3^d) F) t ⊆ shift (3^d) (hits A F (t+3^d)) := by
      rintro _ ⟨⟨x,hx,rfl⟩,ha⟩
      exact ⟨x,⟨hx,by simpa only [Nat.add_assoc] using ha⟩,rfl⟩
    have hfin : (hits A F (t+3^d)).Finite :=
      ((fan_finite _ _).subset hF).subset fun _ hx => hx.1
    have := Nat.lt_pow_self (n := d) (by decide : 1 < 3)
    refine ⟨t+3^d,by omega,?_⟩
    exact ht.trans ((ncard_le_ncard hsub (hfin.image _)).trans (shift_size _ _).le)

theorem sample_pair {A : Set ℕ} {q H J : ℕ} (h : lateSamples A q H J) (hj : 2 ≤ J)
    {m : ℕ} {F : Set ℕ} (hF : F ⊆ fan q m) (he : H ≤ F.ncard) :
    ∃ a ∈ F, ∃ b ∈ F, a ≠ b ∧ (a:ℤ)-b ∈ D_A A := by
  have hfin := (fan_finite _ _).subset hF
  obtain ⟨W,hw,hw'⟩ := Set.exists_subset_card_eq he
  let V := {z : ℤ | ∃ a ∈ F, ∃ b ∈ F, a ≠ b ∧ (a:ℤ)-b = z}
  have hv : V.Finite := by
    refine ((hfin.prod hfin).image (fun ab => (ab.1:ℤ) - ab.2)).subset ?_
    rintro z ⟨a,ha,b,hb,_,rfl⟩
    exact ⟨(a,b),⟨ha,hb⟩,rfl⟩
  by_contra hb
  have hlim : ∀ z ∈ V, ∃ N : ℕ, ∀ a b : ℕ, a ∈ A → b ∈ A → N ≤ a → N ≤ b →
      (a:ℤ) - b ≠ z := by
    rintro _ ⟨u,hu,v,hv,hne,rfl⟩
    have hno : (u:ℤ)-v ∉ D_A A := fun hg => hb ⟨u,hu,v,hv,hne,hg⟩
    rw [mem_iff] at hno
    exact not_forall.mp hno |>.imp fun _ h _ _ ha hb ha' hb' he =>
      h ⟨_,_,ha,hb,ha',hb',he⟩
  choose! cut hcut using hlim
  obtain ⟨N,hN⟩ := (hv.image cut).exists_le
  obtain ⟨t,ht,hh⟩ := h m W (hw.trans hF) hw' N
  have hwf : (hits A W t).Finite := (hfin.subset hw).subset fun _ hx => hx.1
  obtain ⟨u,⟨hu,hu'⟩,v,⟨hv,hv'⟩,hne⟩ :=
    (one_lt_ncard hwf).mp (show 1 < (hits A W t).ncard by omega)
  have hz : (u:ℤ)-v ∈ V := ⟨u,hw hu,v,hw hv,hne,rfl⟩
  have := hN _ (mem_image_of_mem cut hz)
  exact hcut _ hz _ _ hu' hv' (by omega) (by omega) (by omega)

def reflected (S : Set ℤ) := ∀ z ∈ S, -z ∈ S

def free (S : Set ℤ) (F : Set ℕ) :=
  ∀ x ∈ F, ∀ y ∈ F, x ≠ y → (x:ℤ) - y ∉ S

def boundedFree (S : Set ℤ) (q H : ℕ) :=
  ∀ m, ∀ F ⊆ fan q m, H ≤ F.ncard → ¬free S F

theorem flip (A : Set ℕ) : reflected (D_A A) := by
  intro d hd
  apply (mem_iff _ _).mpr
  intro N
  obtain ⟨a,b,ha,hb,ha',hb',he⟩ := (mem_iff _ _).mp hd N
  exact ⟨b,a,hb,ha,hb',ha',by omega⟩

theorem avoid_multiple {S : Set ℤ} (h : ¬ HasBoundedGaps S) (m : ℕ) :
    ∃ z : ℤ, (3:ℤ)^m ∣ z ∧ z ≠ 0 ∧
      ∀ a b : ℕ, 2*a < 3^m → 2*b < 3^m → z + a - b ∉ S := by
  have ht : 0 < (3:ℕ)^m := Nat.pow_pos (by decide)
  have he : ¬∀ z : ℤ, ∃ d ∈ S, z ≤ d ∧ d < z+((5 * 3^m : ℕ):ℤ) :=
    fun h' => h ⟨5*3^m,by omega,h'⟩
  obtain ⟨u,hu⟩ := not_forall.mp he
  let Q := (3:ℤ)^m
  have hp : 0 < Q := by unfold Q; exact_mod_cast ht
  let w := u+2*Q
  let v := w - w%Q
  have h1 := Int.emod_nonneg w hp.ne'
  have h2 := Int.emod_lt_of_pos w hp
  have h3 := Int.emod_add_mul_ediv w Q
  have hv : Q ∣ v := ⟨w/Q,by unfold v; omega⟩
  have hq : (3^m:ℕ) = Q := by simp [Q]
  have hw : u+Q < v ∧ v ≤ u+2*Q := by unfold v w at *; omega
  push_cast at hu
  by_cases hh : v = 0
  · refine ⟨Q,dvd_refl _,hp.ne',?_⟩
    intro a b ha hb hd
    exact hu ⟨_,hd,by unfold Q at *; omega,by unfold Q at *; omega⟩
  refine ⟨v,hv,hh,?_⟩
  intro a b ha hb hd
  exact hu ⟨_,hd,by unfold Q at *; omega,by unfold Q at *; omega⟩

theorem double_free {S : Set ℤ} (hs : reflected S) (h : ¬ HasBoundedGaps S)
    {q m : ℕ} (hm : q ≤ m) {F : Set ℕ} (hf : F ⊆ fan q m) (hr : free S F) :
    ∃ n ≥ q, ∃ W ⊆ fan q n, free S W ∧ W.ncard = 2*F.ncard := by
  obtain ⟨z,hz,hne,hno⟩ := avoid_multiple h m
  let n := m + 2*z.natAbs
  have hmn : m ≤ n := by unfold n; omega
  have hg : (n:ℤ) < (3:ℤ)^n := by exact_mod_cast (Nat.lt_pow_self (n := n) (by decide : 1 < 3))
  obtain ⟨a,ha,b,hb,hab⟩ := realize hmn z hz (by unfold n at *; omega) (by unfold n at *; omega)
  have sub : ∀ c ∈ fan m n, shift c F ⊆ fan q n := by
    rintro c hc _ ⟨x,hx,rfl⟩
    exact (splitFan hmn _).mpr ⟨c,by rwa [max_eq_right hm],x,hf hx,rfl⟩
  have cross : ∀ x ∈ shift a F, ∀ y ∈ shift b F, (x:ℤ) - y ∉ S := by
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
    have := hno x y (shortFan (hf hx)) (shortFan (hf hy))
    rwa [show (((a+x:ℕ):ℤ) - (b+y:ℕ)) = z+x-y by omega]
  have dis : Disjoint (shift a F) (shift b F) := by
    apply disjoint_left.mpr
    rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,he⟩
    have hx' := shortFan (hf hx)
    have hy' := shortFan (hf hy)
    change b + y = a + x at he
    have hl : (3:ℕ)^m ≤ z.natAbs := by
      simpa [Int.natAbs_pow] using (Nat.le_of_dvd (Int.natAbs_pos.mpr hne) (Int.natAbs_dvd_natAbs.mpr hz))
    omega
  have sameShift : ∀ c, free S (shift c F) := by
    rintro c _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ hn
    rw [show (((c+x:ℕ):ℤ) - (c+y:ℕ)) = (x:ℤ)-y by omega]
    change c + x ≠ c + y at hn
    exact hr _ hx _ hy (by omega)
  have fin := (fan_finite _ _).subset hf
  refine ⟨n,hm.trans hmn,_,union_subset (sub _ ha) (sub _ hb),?_,?_⟩
  · rintro x (hx|hx) y (hy|hy) hn
    · exact sameShift a _ hx _ hy hn
    · exact cross _ hx _ hy
    · intro hd
      exact cross _ hy _ hx (by rw [show (y:ℤ)-x = -((x:ℤ)-y) by omega]; exact hs _ hd)
    · exact sameShift b _ hx _ hy hn
  · rw [ncard_union_eq dis (fin.image _) (fin.image _),shift_size,shift_size,two_mul]

theorem force {S : Set ℤ} {q H : ℕ} (hs : reflected S)
    (h : boundedFree S q H) : HasBoundedGaps S := by
  by_contra hb
  have large (j : ℕ) : ∃ n ≥ q, ∃ F ⊆ fan q n, free S F ∧ j < F.ncard := by
    induction j with
    | zero =>
      refine ⟨q,le_rfl,{0},singleton_subset_iff.mpr (startFan _ _),?_,by simp⟩
      simp [free]
    | succ j ih =>
      obtain ⟨n,hn,F,hf,hr,hc⟩ := ih
      obtain ⟨d,hd,W,hw,hl,he⟩ := double_free hs hb hn hf hr
      exact ⟨d,hd,W,hw,hl,by omega⟩
  obtain ⟨d,_,F,hf,hr,hc⟩ := large H
  exact h _ _ hf hc.le hr

theorem sample_bound {A : Set ℕ} {q H J : ℕ} (h : lateSamples A q H J) (hj : 2 ≤ J) :
    boundedFree (D_A A) q H := by
  intro n F hf he hr
  obtain ⟨a,ha,b,hb,hn,hz⟩ := sample_pair h hj hf he
  exact hr _ ha _ hb hn hz

def containsFree (S : Set ℤ) (F : Set ℕ) (H : ℕ) : Prop :=
  ∃ W ⊆ F, free S W ∧ H ≤ W.ncard

def absent (S : Set ℤ) (F : Set ℕ) (x : ℕ) := {y | y ∈ F ∧ y ≠ x ∧ (x:ℤ) - y ∉ S}

theorem extend_free {S : Set ℤ} (hs : reflected S) {F : Set ℕ} (hf : F.Finite)
    {x : ℕ} (hx : x ∈ F) {H : ℕ} (h : containsFree S (absent S F x) H) :
    containsFree S F (H+1) := by
  obtain ⟨W,hw,hr,hc⟩ := h
  have hh : W ⊆ F := fun _ hy => (hw hy).1
  have nh : x ∉ W := fun hy => (hw hy).2.1 rfl
  refine ⟨insert x W,insert_subset hx hh,?_,?_⟩
  · rintro a (rfl|ha) b (rfl|hb) hn
    · exact (hn rfl).elim
    · exact (hw hb).2.2
    · intro hd
      exact (hw ha).2.2 (by rw [show (b:ℤ)-a = -((a:ℤ)-b) by omega]; exact hs _ hd)
    · exact hr _ ha _ hb hn
  · rw [ncard_insert_of_notMem nh (hf.subset hh)]
    omega

theorem ramsey {S T : Set ℤ} (hs : reflected S) (ht : reflected T)
    (n h k : ℕ) (hn : h+k ≤ n) {F : Set ℕ} (hf : F.Finite)
    (hb : free (S ∩ T) F) (hc : 2^n ≤ F.ncard) : containsFree S F h ∨ containsFree T F k := by
  induction n generalizing h k F with
  | zero =>
    by_cases hz : h = 0
    · exact Or.inl ⟨∅,empty_subset _,by simp [free],by omega⟩
    omega
  | succ n ih =>
    by_cases hz : h = 0
    · exact Or.inl ⟨∅,empty_subset _,by simp [free],by omega⟩
    by_cases hw : k = 0
    · exact Or.inr ⟨∅,empty_subset _,by simp [free],by omega⟩
    obtain ⟨x,hx⟩ := (ncard_pos hf).mp (lt_of_lt_of_le (Nat.pow_pos (by decide)) hc)
    have ss : absent S F x ⊆ F := fun _ hy => hy.1
    have st : absent T F x ⊆ F := fun _ hy => hy.1
    have sc : F ⊆ insert x (absent S F x ∪ absent T F x) := by
      intro y hy
      by_cases he : y = x
      · exact Or.inl he
      right
      by_cases hy' : (x:ℤ)-y ∈ S
      · exact Or.inr ⟨hy,he,fun hy'' => hb x hx y hy (Ne.symm he) ⟨hy',hy''⟩⟩
      exact Or.inl ⟨hy,he,hy'⟩
    have cl := (ncard_le_ncard sc (((hf.subset ss).union (hf.subset st)).insert x)).trans
      (ncard_insert_le _ _)
    have cu := ncard_union_le (absent S F x) (absent T F x)
    rw [pow_succ] at hc
    by_cases hl : 2^n ≤ (absent S F x).ncard
    · rcases ih (h-1) k (by omega) (hf.subset ss)
          (fun _ hy _ hz => hb _ (ss hy) _ (ss hz)) hl with hi|⟨W,ha,hr,hc⟩
      · left
        have := extend_free hs hf hx hi
        rwa [Nat.sub_add_cancel (by omega : 1 ≤ h)] at this
      exact Or.inr ⟨W,ha.trans ss,hr,hc⟩
    rcases ih h (k-1) (by omega) (hf.subset st)
        (fun _ hy _ hz => hb _ (st hy) _ (st hz)) (by omega) with ⟨W,ha,hr,hc⟩|hi
    · exact Or.inl ⟨W,ha.trans st,hr,hc⟩
    right
    have := extend_free ht hf hx hi
    rwa [Nat.sub_add_cancel (by omega : 1 ≤ k)] at this

theorem weaken_floor {p q n : ℕ} (hp : p ≤ q) : fan q n ⊆ fan p n := by
  induction n with
  | zero => exact Subset.rfl
  | succ n ih =>
    rintro x ⟨y,hy,rfl|⟨h,rfl⟩⟩
    · exact ⟨_,ih hy,Or.inl rfl⟩
    · exact ⟨_,ih hy,Or.inr ⟨hp.trans h,rfl⟩⟩

def goodRelation (S : Set ℤ) := reflected S ∧ ∃ q H, boundedFree S q H

theorem combine {S T : Set ℤ} (hs : goodRelation S) (ht : goodRelation T) :
    goodRelation (S ∩ T) := by
  obtain ⟨hs,p,h,hp⟩ := hs
  obtain ⟨ht,q,k,hq⟩ := ht
  refine ⟨fun _ h => ⟨hs _ h.1,ht _ h.2⟩,max p q,2^(h+k),?_⟩
  intro m F hf hc hb
  rcases ramsey hs ht (h+k) h k le_rfl ((fan_finite _ _).subset hf) hb hc with
    ⟨W,hw,hr,hc⟩|⟨W,hw,hr,hc⟩
  · exact hp m W ((hw.trans hf).trans (weaken_floor (le_max_left _ _))) hc hr
  exact hq m W ((hw.trans hf).trans (weaken_floor (le_max_right _ _))) hc hr

theorem all_good : goodRelation Set.univ := by
  refine ⟨fun _ _ => mem_univ _,0,2,?_⟩
  intro m F hf hc hb
  obtain ⟨x,hx,y,hy,hn⟩ := (one_lt_ncard ((fan_finite _ _).subset hf)).mp hc
  exact hb _ hx _ hy hn (mem_univ _)

theorem several {ι : Type} {I : Set ι} (hi : I.Finite) (S : ι → Set ℤ)
    (h : ∀ i ∈ I, goodRelation (S i)) : goodRelation {z | ∀ i ∈ I, z ∈ S i} := by
  induction I, hi using Set.Finite.induction_on with
  | empty => simpa using all_good
  | @insert a I hn _ ih =>
    have he : {z | ∀ i ∈ insert a I, z ∈ S i} = S a ∩ {z | ∀ i ∈ I, z ∈ S i} := by
      ext z
      simp
    rw [he]
    exact combine (h a (mem_insert _ _)) (ih fun i hi => h i (mem_insert_of_mem _ hi))

theorem simultaneous {ι : Type} [Finite ι] (A : ι → Set ℕ)
    (h : ∀ i, ∃ q H, lateSamples (A i) q H 2) :
    HasBoundedGaps {z | ∀ i, z ∈ D_A (A i)} := by
  have hh (i : ι) : goodRelation (D_A (A i)) := by
    obtain ⟨q,H,hx⟩ := h i
    exact ⟨flip _,q,H,sample_bound hx le_rfl⟩
  have hu : goodRelation {z | ∀ i, z ∈ D_A (A i)} := by
    simpa using several (@Set.finite_univ ι _) (fun i => D_A (A i)) (fun i _ => hh i)
  obtain ⟨hr,_,_,hb⟩ := hu
  exact force hr hb

def pad (b : ℕ → ℕ) (i : ℕ) := b (Erdos332.width i)

def installed (T : Set ℕ) (i : ℕ) : Prop :=
  (loc i).1 = 0 ∧ mulIdx i ≤ (loc i).2 ∧
  (Erdos332.width i ∈ T → (loc i).2 = mulIdx i)

def islands (T : Set ℕ) (b : ℕ → ℕ) :=
  {a : ℕ | ∃ i, installed T i ∧ slot (pad b) i a}

theorem put_pair {T : Set ℕ} (b : ℕ → ℕ) {d N : ℕ} (hd : 0 < d)
    (h : d ∈ T → N ≤ b d) :
    ∃ a ≥ N, a ∈ islands T b ∧ a+d ∈ islands T b := by
  let r := d-1
  let n := if d ∈ T then r else max r N
  let i := encode 0 n r
  have he : Erdos332.width i = d := by
    simp [Erdos332.width,i,r]
    omega
  have hi : installed T i := by
    unfold installed
    rw [he]
    simp only [i,loc_encode,mul_encode]
    exact ⟨trivial,by unfold n; split <;> omega,fun he => by simp [n,he]⟩
  have hn : N ≤ start (pad b) i := by
    by_cases ht : d ∈ T
    · have hp := (start_ge (pad b) i).2
      unfold pad at hp
      rw [he] at hp
      exact (h ht).trans hp
    have nl : N ≤ n := by simp [n,ht]
    have ni : n ≤ i := le_trans (Nat.right_le_pair 0 n) (Nat.left_le_pair _ _)
    exact (nl.trans ni).trans (start_ge _ i).1
  refine ⟨_,hn,⟨i,hi,Or.inl rfl⟩,i,hi,Or.inr ?_⟩
  rw [he]

theorem avoids {T : Set ℕ} (b : ℕ → ℕ) {d : ℕ} (hd : 0 < d) (ht : d ∈ T) :
    (d:ℤ) ∉ D_A (islands T b) := by
  let K := encode 0 (d-1) (d-1) + 1 + d
  intro h
  obtain ⟨a,c,⟨i,hg,hi⟩,⟨j,_,hj⟩,h1,h2,he⟩ :=
    (mem_iff _ _).mp h (start (pad b) K)
  have ih := high_index hi h1
  have jh := high_index hj h2
  rcases lt_trichotomy i j with hij|hij|hij
  · have := Erdos332.separate hij hi hj
    omega
  · subst j
    have hw : Erdos332.width i = d := by unfold slot at hi hj; omega
    obtain ⟨hl,_,hr⟩ := hg
    have hu := hr (by rwa [hw])
    unfold Erdos332.width at hw
    rw [hl] at hw
    simp only [pow_zero,one_mul] at hw
    have eq := enc_loc i
    rw [hl,hu,show mulIdx i = d-1 by omega] at eq
    unfold K at ih
    omega
  have := Erdos332.separate hij hj hi
  unfold K at jh
  omega

theorem islands_zero (T : Set ℕ) (b : ℕ → ℕ) : BanachZero (islands T b) := by
  let B := ones (output (pad b) fun _ => true)
  have sub : islands T b ⊆ B := by
    rintro a ⟨i,h,hs⟩
    exact mem_out.mpr ⟨i,hs,h.2.1,rfl⟩
  intro K
  obtain ⟨L,hL⟩ := output_banachZero (pad b) (fun _ => true) K
  refine ⟨L,fun N hN z => ?_⟩
  have he : islands T b ∩ Ico z (z+N) ⊆ B ∩ Ico z (z+N) := fun _ h => ⟨sub h.1,h.2⟩
  exact (Nat.mul_le_mul_left K
    (ncard_le_ncard he ((finite_Ico _ _).subset inter_subset_right))).trans (hL N hN z)

def thick (T : Set ℕ) := ∀ M : ℕ, ∃ t : ℕ, ∀ d : ℕ, t < d → d ≤ t+M → d ∈ T

def two (A : Set ℕ) (P : Set (Set ℕ)) :=
  ∀ F ∈ P, ∃ t : ℕ, ∃ x ∈ F, ∃ y ∈ F, x < y ∧ t+x ∈ A ∧ t+y ∈ A

def blocks (P : Set (Set ℕ)) (T : Set ℕ) (b : ℕ → ℕ) :=
  ∃ F ∈ P, ∀ x ∈ F, ∀ y ∈ F, x < y → y-x ∈ T ∧ b (y-x) < x

def joint {ι : Type} (A : ι → Set ℕ) : Set ℤ := {z | ∀ i, z ∈ D_A (A i)}

def missing {ι : Type} (A : ι → Set ℕ) (i : ι) := {d : ℕ | (d:ℤ) ∉ D_A (A i)}

def joined {ι : Type} (T : ι → Set ℕ) : Set ℕ := {d | ∃ i, d ∈ T i}

theorem obstruction {ι : Type} (A : ι → Set ℕ) :
    ¬ HasBoundedGaps (joint A) ↔ thick (joined (missing A)) := by
  constructor
  · intro hn M
    by_contra hb
    have pos (u : ℕ) : ∃ d ∈ joint A, (u:ℤ) < d ∧ d ≤ (u:ℤ)+M := by
      have hh := not_forall.mp (fun h => hb ⟨u,h⟩)
      obtain ⟨d,hd⟩ := hh
      push Not at hd
      have hd' : d ∉ joined (missing A) := hd.2.2
      exact ⟨(d:ℤ),fun i => Classical.byContradiction fun h => hd' ⟨i,h⟩,by omega,by omega⟩
    obtain ⟨d,hd,hl,hr⟩ := pos 0
    refine hn ⟨M,by omega,?_⟩
    intro z
    by_cases hz : 0 < z
    · obtain ⟨e,he,h1,h2⟩ := pos (z-1).toNat
      exact ⟨e,he,by omega,by omega⟩
    by_cases hh : 0 < z + M
    · exact ⟨0,fun i => zero_mem (hd i),by omega,hh⟩
    obtain ⟨e,he,h1,h2⟩ := pos (-z-M).toNat
    exact ⟨-e,fun i => flip _ _ (he i),by omega,by omega⟩
  rintro h ⟨M,_,hg⟩
  obtain ⟨t,ht⟩ := h M
  obtain ⟨d,hd,hl,hr⟩ := hg ((t:ℤ)+1)
  obtain ⟨i,hi⟩ := ht d.toNat (by omega) (by omega)
  exact hi (by rw [show (d.toNat:ℤ) = d by omega]; exact hd i)

theorem cutoffs (A : Set ℕ) : ∃ b : ℕ → ℕ, ∀ d : ℕ, (d:ℤ) ∉ D_A A →
    ∀ x ∈ A, x+d ∈ A → x ≤ b d := by
  have he (d : ℕ) : ∃ N : ℕ, (d:ℤ) ∉ D_A A → ∀ x ∈ A, x+d ∈ A → x ≤ N := by
    by_cases hh : (d:ℤ) ∈ D_A A
    · exact ⟨0,fun hn => (hn hh).elim⟩
    rw [mem_iff] at hh
    obtain ⟨N,hN⟩ := not_forall.mp hh
    refine ⟨N,fun _ x hx hd => ?_⟩
    by_contra! h
    exact hN ⟨_,_,hd,hx,by omega,by omega,by omega⟩
  exact Classical.axiomOfChoice he

theorem install {P : Set (Set ℕ)} {T : Set ℕ} {b : ℕ → ℕ} (h : ¬ blocks P T b) :
    two (islands T b) P := by
  intro F hf
  unfold blocks at h
  push Not at h
  obtain ⟨x,hx,y,hy,hl,hb⟩ := h F hf
  obtain ⟨a,ha,ha',ha''⟩ := put_pair b (by omega : 0 < y-x)
    (show y-x ∈ T → x ≤ b (y-x) from hb)
  refine ⟨a-x,x,hx,y,hy,hl,?_,?_⟩
  · rwa [show a-x+x=a by omega]
  rwa [show a-x+y=a+(y-x) by omega]

def law {ι : Type} (P : ι → Set (Set ℕ)) :=
  ∀ T : ι → Set ℕ, thick (joined T) → ∀ b : ι → ℕ → ℕ, ∃ i, blocks (P i) (T i) (b i)

theorem law_positive {ι : Type} {P : ι → Set (Set ℕ)} (h : law P)
    (A : ι → Set ℕ) (ha : ∀ i, two (A i) (P i)) : HasBoundedGaps (joint A) := by
  by_contra hb
  choose b cut using fun i => cutoffs (A i)
  obtain ⟨i,F,hf,g⟩ := h _ ((obstruction _).mp hb) b
  obtain ⟨t,x,hx,y,hy,hl,hx',hy'⟩ := ha i F hf
  obtain ⟨hm,hc⟩ := g x hx y hy hl
  have := cut i _ hm _ hx' (by rwa [show t+x+(y-x) = t+y by omega])
  omega

theorem law_counter {ι : Type} {P : ι → Set (Set ℕ)} (h : ¬ law P) :
    ∃ A : ι → Set ℕ, (∀ i, two (A i) (P i) ∧ BanachZero (A i)) ∧
      ¬HasBoundedGaps (joint A) := by
  unfold law at h
  push Not at h
  obtain ⟨T,ht,b,hb⟩ := h
  let A (i : ι) := islands (T i) (b i)
  refine ⟨A,fun i => ⟨install (hb i),islands_zero _ _⟩,(obstruction A).mpr ?_⟩
  intro M
  obtain ⟨t,hh⟩ := ht M
  refine ⟨t,fun d hd hl => ?_⟩
  obtain ⟨i,hi⟩ := hh d hd hl
  exact ⟨i,avoids _ (by omega) hi⟩

theorem universal {ι : Type} (P : ι → Set (Set ℕ)) :
    (∀ A : ι → Set ℕ, (∀ i, two (A i) (P i)) → HasBoundedGaps (joint A)) ↔ law P := by
  refine ⟨fun h => ?_,fun h => law_positive h⟩
  by_contra hb
  obtain ⟨A,ha,hg⟩ := law_counter hb
  exact hg (h A fun i => (ha i).1)

def finiteTests (P : Set (Set ℕ)) := ∀ F ∈ P, F.Finite ∧ 2 ≤ F.ncard

def trapped (T : Set ℕ) (F : Set ℕ) := ∀ x ∈ F, ∀ y ∈ F, x < y → y-x ∈ T

def fixedSpan (P : Set (Set ℕ)) (T : Set ℕ) :=
  ∃ d : ℕ, ∀ N, ∃ F ∈ P, ∃ a ∈ F, ∃ b ∈ F,
    a < b ∧ b-a = d ∧ N < a ∧ (∀ x ∈ F, a ≤ x ∧ x ≤ b) ∧ trapped T F

theorem endpoints {F : Set ℕ} (h : F.Finite) (hh : 2 ≤ F.ncard) :
    ∃ a ∈ F, ∃ b ∈ F, a < b ∧ ∀ x ∈ F, a ≤ x ∧ x ≤ b := by
  obtain ⟨x,hx,y,hy,hn⟩ := (one_lt_ncard h).mp hh
  obtain ⟨a,ha,la⟩ := Set.Finite.exists_minimalFor id F h ⟨x,hx⟩
  obtain ⟨b,hb,lb⟩ := Set.Finite.exists_maximalFor id F h ⟨x,hx⟩
  have he (z) (hz : z ∈ F) : a ≤ z ∧ z ≤ b := by
    have hu : z ≤ a → a ≤ z := la hz
    have hv : b ≤ z → z ≤ b := lb hz
    omega
  have := he x hx
  have := he y hy
  exact ⟨a,ha,b,hb,by omega,he⟩

theorem span_iff {P : Set (Set ℕ)} (h : finiteTests P) (T : Set ℕ) :
    (∀ b, blocks P T b) ↔ fixedSpan P T := by
  constructor
  · intro hb
    by_contra hn
    unfold fixedSpan at hn
    push Not at hn
    choose cut hc using hn
    obtain ⟨F,hf,hr⟩ := hb cut
    obtain ⟨a,ha,b,hb,hl,he⟩ := endpoints (h F hf).1 (h F hf).2
    exact hc (b-a) F hf a ha b hb hl rfl (hr _ ha _ hb hl).2 he
      (fun x hx y hy hd => (hr x hx y hy hd).1)
  rintro ⟨d,h⟩ g
  obtain ⟨M,hm⟩ := ((finite_Iic d).image g).exists_le
  obtain ⟨F,hf,a,ha,b,hb,hl,hd,hn,he,ht⟩ := h M
  refine ⟨F,hf,fun x hx y hy hxy => ⟨ht x hx y hy hxy,?_⟩⟩
  have := he x hx
  have := he y hy
  have := hm _ (mem_image_of_mem g (show y-x ∈ Iic d from mem_Iic.mpr (by omega)))
  omega

theorem span_classification {ι : Type} (P : ι → Set (Set ℕ)) (hf : ∀ i, finiteTests (P i)) :
    (∀ A : ι → Set ℕ, (∀ i, two (A i) (P i)) → HasBoundedGaps (joint A)) ↔
      ∀ T : ι → Set ℕ, thick (joined T) → ∃ i, fixedSpan (P i) (T i) := by
  rw [universal]
  constructor
  · intro h T ht
    by_contra! hn
    have ex : ∀ i, ∃ b, ¬blocks (P i) (T i) b :=
      fun i => not_forall.mp (mt (span_iff (hf i) (T i)).mp (hn i))
    choose b hb using ex
    obtain ⟨i,hi⟩ := h T ht b
    exact hb i hi
  intro h T ht b
  obtain ⟨i,hi⟩ := h T ht
  exact ⟨i,(span_iff (hf i) (T i)).mpr hi (b i)⟩

theorem exactly (P : Set (Set ℕ)) (hf : finiteTests P) :
    (∀ A, two A P → HasBoundedGaps (D_A A)) ↔
      ∀ T, thick T → fixedSpan P T := by
  have h := span_classification (fun _ : Unit => P) (fun _ => hf)
  constructor
  · intro hall T ht
    have hu (A : Unit → Set ℕ) (ha : ∀ i, two (A i) P) : HasBoundedGaps (joint A) := by
      have hh : joint A = D_A (A ()) := by
        ext z
        exact ⟨fun h => h (),fun h i => by cases i; exact h⟩
      rw [hh]
      exact hall _ (ha ())
    obtain ⟨_,hi⟩ := h.mp hu (fun _ => T) (by simpa [joined] using ht)
    exact hi
  intro hs A ha
  have hu : ∀ T : Unit → Set ℕ, thick (joined T) → ∃ i, fixedSpan P (T i) := by
    intro T ht
    have he : joined T = T () := by
      ext d
      constructor
      · rintro ⟨⟨⟩,hd⟩
        exact hd
      exact fun hd => ⟨(),hd⟩
    rw [he] at ht
    exact ⟨(),hs _ ht⟩
  simpa [joint] using (h.mpr hu (fun _ => A) (fun _ => ha))

end Patch

open Patch

theorem digits_of_fan {x n : ℕ} (h : x ∈ fan 0 n) :
    ∃ E : Finset ℕ, (∀ i ∈ E, i < n) ∧ x = ∑ i ∈ E, (3:ℕ)^i := by
  induction n generalizing x with
  | zero =>
    simp [fan] at h
    exact ⟨∅,by simp,by simp [h]⟩
  | succ n ih =>
    obtain ⟨y,hy,e⟩ := h
    obtain ⟨E,b,yEq⟩ := ih hy
    rcases e with rfl | ⟨_,rfl⟩
    · exact ⟨E,fun i hi => (b _ hi).trans (Nat.lt_succ_self _),yEq⟩
    · have hnot : n ∉ E := fun hn => (Nat.lt_irrefl _ (b _ hn))
      refine ⟨insert n E,?_,by rw [Finset.sum_insert hnot,yEq]⟩
      intro i hi
      rcases Finset.mem_insert.mp hi with rfl|a
      · exact Nat.lt_succ_self _
      exact (b _ a).trans (Nat.lt_succ_self _)

theorem fan_of_digits (E : Finset ℕ) (n : ℕ) (h : ∀ i ∈ E, i < n) :
    (∑ i ∈ E, (3:ℕ)^i) ∈ fan 0 n := by
  induction E using Finset.induction_on_max generalizing n with
  | empty => simpa using startFan 0 n
  | insert x E b ih =>
    have out : x ∉ E := fun hx => Nat.lt_irrefl _ (b _ hx)
    have hx := h x (Finset.mem_insert_self _ _)
    rw [Finset.sum_insert out]
    apply fan_expand (m := x+1) _ hx
    exact ⟨_,ih x b,Or.inr ⟨Nat.zero_le _,rfl⟩⟩

theorem successes {A : Set ℕ} (a : uniformCondition A) :
    ∃ H ≥ 2, samples A (fun _ => True) (fun _ => 0) H 2 := by
  obtain ⟨H,hh,h⟩ := a
  refine ⟨H,hh,?_⟩
  intro d _ F hf he
  have fin := (fan_finite _ _).subset hf
  have terms (x : ℕ) (hx : x ∈ F) : ∃ E : Finset ℕ, x = ∑ i ∈ E, (3:ℕ)^i := by
    obtain ⟨E,_,e⟩ := digits_of_fan (hf hx)
    exact ⟨E,e⟩
  obtain ⟨t,x,hx,y,hy,lt,ax,ay⟩ := h F fin he terms
  have small : (hits A F t).Finite := fin.subset fun _ hu => hu.1
  exact ⟨t,(one_lt_ncard small).mpr ⟨x,⟨hx,ax⟩,y,⟨hy,ay⟩,lt.ne⟩⟩

theorem sparse_passes :
    uniformCondition ternary ∧ BanachZero ternary ∧
    ∀ x ∈ ternary, ∀ y ∈ ternary, ∀ z ∈ ternary, x + z = 2*y → x = y := by
  refine ⟨⟨2, le_rfl, ?_⟩, sparse Subset.rfl, no_three Subset.rfl⟩
  intro F hf hc hF
  have inside (x : ℕ) (hx : x ∈ F) : 0+x ∈ ternary := by
    obtain ⟨E,e⟩ := hF x hx
    obtain ⟨n,hn⟩ := E.finite_toSet.bddAbove
    rw [zero_add, e]
    exact ⟨n+1,fan_of_digits E (n+1) (fun i hi => Nat.lt_succ_of_le (hn hi))⟩
  obtain ⟨x,hx,y,hy,ne⟩ := (one_lt_ncard hf).mp (by omega)
  rcases ne.lt_or_gt with lt|lt
  · exact ⟨0,x,hx,y,hy,lt,inside x hx,inside y hy⟩
  exact ⟨0,y,hy,x,hx,lt,inside y hy,inside x hx⟩

namespace Probe

def bound (M : ℕ) (A : Set ℕ) := ∀ z : ℤ, ∃ s ∈ D_A A, z ≤ s ∧ s < z+(M:ℤ)

def run (M : ℕ) (S : Set ℕ) := ∃ d : ℕ, 0 < d ∧ ∀ i < M, d+i ∈ S

def distances (F : Set ℕ) := {d : ℕ | 0 < d ∧ ∃ x ∈ F, x+d ∈ F}

def tests (M : ℕ) : Set (Set ℕ) :=
  {F | F.Finite ∧ F.ncard ≤ 2*M ∧ run M (distances F)}

theorem small_test {M : ℕ} (hm : 0 < M) : finiteTests (tests M) := by
  rintro F ⟨hf,_,d,_,hd⟩
  obtain ⟨p,x,hx,hy⟩ := hd 0 hm
  exact ⟨hf,(one_lt_ncard hf).mpr ⟨x,hx,_,hy,by omega⟩⟩

theorem accepts {M : ℕ} (A : Set ℕ) (h : bound M A) : two A (tests M) := by
  rintro F ⟨_,_,d,_,hd⟩
  obtain ⟨z,hz,h1,h2⟩ := h d
  let i := (z-d).toNat
  have he : z = ((d+i:ℕ):ℤ) := by unfold i; omega
  obtain ⟨p,x,hx,hy⟩ := hd i (by unfold i; omega)
  obtain ⟨a,b,ha,hb,_,hbx,hz'⟩ := (mem_iff _ _).mp hz x
  exact ⟨b-x,x,hx,_,hy,by omega,by rwa [show b-x+x=b by omega],
    by rwa [show b-x+(x+(d+i))=a by omega]⟩

/-- Adjoin a new pair to the right of an entire finite configuration.
Its two endpoints may be placed arbitrarily far beyond all previous ones. -/
theorem add_pair {T F : Set ℕ} (ht : thick T) (hf : F.Finite)
    (hs : trapped T F) {d : ℕ} (hd : 0 < d) (hd' : d ∈ T) :
    ∃ a : ℕ, (∀ x ∈ F, x < a) ∧ trapped T (insert a (insert (a+d) F)) := by
  obtain ⟨B,hB⟩ := hf.bddAbove
  obtain ⟨t,h⟩ := ht (1+B+d)
  let a := t+1+B
  have later (x : ℕ) (hx : x ∈ F) : x < a := by
    have := hB hx
    unfold a
    omega
  refine ⟨a,later,?_⟩
  rintro x (rfl|rfl|hx) y (rfl|rfl|hy) hxy
  · omega
  · rwa [Nat.add_sub_cancel_left]
  · have := later _ hy
    omega
  · omega
  · omega
  · have := later _ hy
    omega
  · have := hB hx
    exact h _ (by unfold a; omega) (by unfold a; omega)
  · have := hB hx
    exact h _ (by unfold a; omega) (by unfold a; omega)
  · exact hs _ hx _ hy hxy

theorem grow {T : Set ℕ} (ht : thick T) (d : ℕ) (hd : 0 < d)
    (m : ℕ) (h : ∀ i < m, d+i ∈ T) :
    ∃ F : Set ℕ, F.Finite ∧ F.ncard ≤ 2*m ∧ trapped T F ∧
      ∀ i < m, d+i ∈ distances F := by
  induction m with
  | zero =>
    exact ⟨∅,finite_empty,by simp,by simp [trapped],by simp⟩
  | succ m ih =>
    obtain ⟨F,hf,hb,hs,hh⟩ := ih (fun i hi => h i (by omega))
    obtain ⟨a,_,ha⟩ := add_pair ht hf hs (show 0 < d+m by omega) (h m (by omega))
    refine ⟨_,(hf.insert (a+(d+m))).insert a,?_,ha,?_⟩
    · have h1 := ncard_insert_le a (insert (a+(d+m)) F)
      have h2 := ncard_insert_le (a+(d+m)) F
      omega
    intro i hi
    by_cases he : i=m
    · subst i
      exact ⟨by omega,a,Or.inl rfl,Or.inr (Or.inl rfl)⟩
    obtain ⟨h0,x,hx,hy⟩ := hh i (by omega)
    exact ⟨h0,x,Or.inr (Or.inr hx),Or.inr (Or.inr hy)⟩

theorem succeeds {M : ℕ} (hm : 0 < M) :
    ∀ A : Set ℕ, two A (tests M) → HasBoundedGaps (D_A A) := by
  apply (exactly (tests M) (small_test hm)).mpr
  intro T ht
  obtain ⟨t,h⟩ := ht M
  obtain ⟨F,hf,hb,hs,hF⟩ := grow ht (t+1) (by omega) M
    (fun i hi => h _ (by omega) (by omega))
  obtain ⟨a,ha,b,hb',hlab,he⟩ := endpoints hf
    ((small_test hm F ⟨hf,hb,t+1,by omega,hF⟩).2)
  refine ⟨b-a,?_⟩
  intro N
  let q := N+1
  have sq : ∀ x ∈ F, q+x ∈ shift q F := fun _ hx => ⟨_,hx,rfl⟩
  refine ⟨shift q F,⟨hf.image _,by rwa [shift_size],t+1,by omega,?_⟩,q+a,sq a ha,q+b,
    sq b hb',by omega,by omega,by unfold q; omega,?_,?_⟩
  · intro i hi
    obtain ⟨hd,x,hx,hy⟩ := hF i hi
    exact ⟨hd,q+x,sq _ hx,by rw [Nat.add_assoc]; exact sq _ hy⟩
  · rintro _ ⟨x,hx,rfl⟩
    have := he _ hx
    change q+a ≤ q+x ∧ q+x ≤ q+b
    omega
  · rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ l
    change q+x < q+y at l
    change (q+y)-(q+x) ∈ T
    rw [show (q+y)-(q+x)=y-x by omega]
    exact hs x hx y hy (by omega)

/-- There is one fixed integer parameter. A test asks only for two
distinct hits on one translate of the chosen finite sample. -/
theorem characterize (A : Set ℕ) :
    HasBoundedGaps (D_A A) ↔ ∃ M : ℕ, 0 < M ∧ two A (tests M) := by
  constructor
  · rintro ⟨M,hm,h⟩
    exact ⟨M,hm,accepts A h⟩
  · rintro ⟨_,hm,h⟩
    exact succeeds hm A h

def base (M R : ℕ) : ℕ → ℕ
  | 0 => R+M+1
  | n+1 => 4*(base M R n + n + M + 1)

def bands (M R : ℕ) := {x : ℕ | ∃ n, base M R n ≤ x ∧ x ≤ base M R n + n}

theorem big (M R n : ℕ) : R+M+n < base M R n := by
  induction n with
  | zero => simp [base]
  | succ n ih => rw [base]; omega

theorem jump {M R i j : ℕ} (h : i < j) :
    4*(base M R i + i + M + 1) ≤ base M R j := by
  have sm : StrictMono (base M R) := by
    apply strictMono_nat_of_lt_succ
    intro n
    rw [base]
    omega
  have := sm.monotone (show i+1 ≤ j by omega)
  rwa [base] at this

theorem wide (M R : ℕ) : thick (bands M R) := by
  intro n
  exact ⟨base M R n,fun x he he' => ⟨n,he.le,he'⟩⟩

theorem above {M R x : ℕ} (h : x ∈ bands M R) : R+M < x := by
  obtain ⟨i,hi,_⟩ := h
  have := big M R i
  omega

theorem no_sum {M R x y : ℕ} (hx : x ∈ bands M R) (hy : y ∈ bands M R)
    (hl : x < y+M) (hr : y < x+M) : x+y ∉ bands M R := by
  obtain ⟨i,hi,hi'⟩ := hx
  obtain ⟨j,hj,hj'⟩ := hy
  have he : i=j := by
    rcases lt_trichotomy i j with h|h|h
    · have := jump (M:=M) (R:=R) h
      omega
    · exact h
    · have := jump (M:=M) (R:=R) h
      omega
  subst j
  rintro ⟨k,hk,hk'⟩
  rcases lt_trichotomy i k with h|h|h
  · have := jump (M:=M) (R:=R) h
    omega
  · subst k
    have := big M R i
    omega
  · have := jump (M:=M) (R:=R) h
    omega

theorem far {M R : ℕ} {F : Set ℕ} (hf : trapped (bands M R) F)
    {x y : ℕ} (hx : x ∈ F) (hy : y ∈ F) (hl : x < y+M) (hr : y < x+M) : x = y := by
  rcases lt_trichotomy x y with h|h|h
  · have := above (hf _ hx _ hy h)
    omega
  · exact h
  · have := above (hf _ hy _ hx h)
    omega

theorem length_in {T F : Set ℕ} (ht : trapped T F) {d : ℕ} (h : d ∈ distances F) : d ∈ T := by
  obtain ⟨hd,x,hx,hy⟩ := h
  have hh := ht x hx (x+d) hy (by omega)
  rwa [Nat.add_sub_cancel_left] at hh

/-- All M edges witnessing a run have disjoint endpoints. -/
theorem costly {M R : ℕ} {F : Set ℕ} (hf : F.Finite)
    (ht : trapped (bands M R) F) (hr : run M (distances F)) : 2*M ≤ F.ncard := by
  obtain ⟨d,hd,h⟩ := hr
  choose! x hx hy using fun i hi => (h i hi).2
  have inc (i j : ℕ) (hi : i < M) (hj : j < M) (he : x i = x j) : i=j := by
    have := far ht (hy i hi) (hy j hj) (by omega) (by omega)
    omega
  have ends (i j : ℕ) (hi : i < M) (hj : j < M)
      (he : x i+(d+i) = x j+(d+j)) : i=j := by
    have := far ht (hx i hi) (hx j hj) (by omega) (by omega)
    omega
  have dis (i j : ℕ) (hi : i < M) (hj : j < M) : x i+(d+i) ≠ x j := by
    intro he
    have hn := no_sum (length_in ht (h i hi)) (length_in ht (h j hj)) (by omega) (by omega)
    apply hn
    have hc := ht (x i) (hx i hi) _ (hy j hj) (by omega)
    rwa [show x j+(d+j)-x i=(d+i)+(d+j) by omega] at hc
  let f (i : ℕ) := if i < M then x i else x (i-M)+(d+(i-M))
  have maps : ∀ i ∈ Iio (2*M), f i ∈ F := by
    intro i hi
    rw [mem_Iio] at hi
    unfold f
    split
    · exact hx _ (by omega)
    · exact hy _ (by omega)
  have inj : InjOn f (Iio (2*M)) := by
    intro i hi j hj he
    rw [mem_Iio] at hi hj
    unfold f at he
    split at he <;> split at he
    · exact inc i j (by omega) (by omega) he
    · exact (dis (j-M) i (by omega) (by omega) he.symm).elim
    · exact (dis (i-M) j (by omega) (by omega) he).elim
    · have := ends (i-M) (j-M) (by omega) (by omega) he
      omega
  have hb := ncard_le_ncard_of_injOn f maps inj hf
  rwa [← Finset.coe_Iio, ncard_coe_finset, Nat.card_Iio] at hb

def thin (T : Set ℕ) := islands T (fun _ => 0)

theorem thin_zero (T : Set ℕ) : BanachZero (thin T) := islands_zero _ _

theorem uniform :
    ∃ b : ℕ → ℕ, ∀ T : Set ℕ, ∀ d ∈ T, 0 < d →
      ∀ a ∈ thin T, a+d ∈ thin T → a ≤ b d := by
  choose c hc using fun d : ℕ => cutoffs (thin {d})
  refine ⟨fun d => c d d,?_⟩
  intro T d hd hp a ha ha'
  have sub : thin T ⊆ thin {d} := by
    rintro x ⟨i,⟨he,h1,h2⟩,hx⟩
    refine ⟨i,⟨he,h1,?_⟩,hx⟩
    intro ht
    apply h2
    rw [mem_singleton_iff] at ht
    rwa [ht]
  exact hc d d (avoids _ hp (mem_singleton d)) _ (sub ha) (sub ha')

theorem recovers {T : Set ℕ} {d : ℕ} (h : 0 < d) (hd : d ∉ T) :
    (d:ℤ) ∈ D_A (thin T) := by
  apply (mem_iff _ _).mpr
  intro N
  obtain ⟨a,ha,h1,h2⟩ := put_pair (fun _ => 0) h
    (show d ∈ T → N ≤ 0 from fun ht => (hd ht).elim)
  exact ⟨_,_,h2,h1,by omega,ha,by omega⟩

theorem no_run_bound {M : ℕ} {T : Set ℕ} (ht : ¬run M T) :
    bound M (thin T) := by
  have pos (d : ℕ) (hd : 0 < d) :
      ∃ s ∈ D_A (thin T), (d:ℤ) ≤ s ∧ s < (d:ℤ)+M := by
    have h : ¬∀ i < M, d+i ∈ T := fun h => ht ⟨d,hd,h⟩
    obtain ⟨i,hi⟩ := not_forall.mp h
    have h' := not_imp.mp hi
    exact ⟨_,recovers (by omega) h'.2,by omega,by omega⟩
  intro z
  by_cases hz : 0 < z
  · obtain ⟨s,hs,h1,h2⟩ := pos z.toNat (by omega)
    exact ⟨_,hs,by omega,by omega⟩
  by_cases hh : 0 < z+M
  · obtain ⟨s,hs,_⟩ := pos 1 (by decide)
    exact ⟨0,zero_mem hs,by omega,hh⟩
  obtain ⟨s,hs,h1,h2⟩ := pos (1-z-M).toNat (by omega)
  exact ⟨-s,Patch.flip _ _ hs,by omega,by omega⟩

theorem least {M : ℕ} {T : Set ℕ} (ht : ∀ i : ℕ, 0 < i → i < M → i ∈ T)
    {k : ℕ} (hk : k < M) : ¬bound k (thin T) := by
  intro h
  obtain ⟨s,hs,h1,h2⟩ := h 1
  apply avoids (fun _ => 0) (by omega : 0 < s.toNat) (ht s.toNat (by omega) (by omega))
  rwa [show (s.toNat:ℤ)=s by omega]

def sound (P : Set (Set ℕ)) := ∀ A, two A P → HasBoundedGaps (D_A A)

def less (M : ℕ) (P : Set (Set ℕ)) := ∀ F ∈ P, F.ncard < 2*M

def rejects (b : ℕ → ℕ) (P : Set (Set ℕ)) (S : Set ℕ) :=
  ∃ F ∈ P, ∀ x ∈ F, ∀ y ∈ F, x < y → y-x ∈ S ∧ b (y-x) < x

theorem single {M : ℕ} (b : ℕ → ℕ) (P : Set (Set ℕ))
    (hf : finiteTests P) (hs : sound P) (hb : less M P) (R : ℕ) :
    ∃ S : Set ℕ, ∃ U : ℕ, R < U ∧ (∀ s ∈ S, R+M < s ∧ s ≤ U) ∧
      ¬run M S ∧ rejects b P S := by
  have hh := (exactly P hf).mp hs _ (wide M R)
  obtain ⟨F,hF,h⟩ := (span_iff hf _).mpr hh b
  have tr : trapped (bands M R) F := fun _ hx _ hy hl => (h _ hx _ hy hl).1
  obtain ⟨B,hB⟩ := (hf _ hF).1.bddAbove
  refine ⟨distances F,R+B+1,by omega,?_,?_,F,hF,?_⟩
  · intro s hs
    have := above (length_in tr hs)
    obtain ⟨_,x,_,hy⟩ := hs
    have := hB hy
    omega
  · intro hy
    exact (not_lt.mpr (costly (hf _ hF).1 tr hy)) (hb F hF)
  · intro x hx y hy hl
    exact ⟨⟨by omega,x,hx,by rwa [show x+(y-x)=y by omega]⟩,(h _ hx _ hy hl).2⟩

def levels (u : ℕ → ℕ → ℕ) (M : ℕ) : ℕ → ℕ
  | 0 => M
  | n+1 => u n (levels u M n)

theorem glue {M : ℕ} {S : ℕ → Set ℕ} {p : ℕ → ℕ}
    (h0 : p 0 = M) (h : StrictMono p)
    (hs : ∀ n, ∀ d ∈ S n, p n+M < d ∧ d ≤ p (n+1)) (hr : ∀ n, ¬run M (S n)) :
    ¬run M {d : ℕ | d < M ∨ ∃ n, d ∈ S n} := by
  rintro ⟨d,hd,hh⟩
  have hm : 0 < M := by
    by_contra! hz
    exact hr 0 ⟨1,by omega,fun i hi => (by omega)⟩
  have hd0 : d < M ∨ ∃ n, d ∈ S n := by simpa using hh 0 hm
  rcases hd0 with hlt|⟨n,hn⟩
  · have hc : M < M ∨ ∃ n, M ∈ S n := by
      have := hh (M-d) (by omega)
      rwa [show d+(M-d)=M by omega] at this
    rcases hc with bad|⟨n,hn⟩
    · omega
    · have := hs n M hn
      omega
  have hnr := hs n d hn
  apply hr n
  refine ⟨d,hd,?_⟩
  intro i hi
  rcases hh i hi with hl|⟨k,hk⟩
  · have := h.monotone (Nat.zero_le n)
    omega
  have hkr := hs k (d+i) hk
  rcases lt_trichotomy n k with hnk|hnk|hnk
  · have := h.monotone (show n+1 ≤ k by omega)
    omega
  · rwa [hnk]
  · have := h.monotone (show k+1 ≤ n by omega)
    omega

/-- Every sufficient family limited to less than 2M points per sample
misses some sparse set of exact gap bound M, simultaneously for countably
many families. The failed tests need only demand two hits once. -/
theorem diagonalize (M : ℕ) (P : ℕ → Set (Set ℕ)) (hf : ∀ i, finiteTests (P i))
    (hs : ∀ i, sound (P i)) (hb : ∀ i, less M (P i)) :
    ∃ A : Set ℕ, BanachZero A ∧ bound M A ∧
      (∀ k < M, ¬bound k A) ∧ ∀ i, ¬two A (P i) := by
  obtain ⟨b,hb'⟩ := uniform
  choose S u hu ht hr he using fun i => single b (P i) (hf i) (hs i) (hb i)
  let p := levels u M
  have sm : StrictMono p := strictMono_nat_of_lt_succ (fun i => hu i (p i))
  let T := {d : ℕ | d < M ∨ ∃ i, d ∈ S i (p i)}
  have nr : ¬run M T := glue (p:=p) rfl sm
    (fun i => ht i (p i)) (fun i => hr i (p i))
  refine ⟨thin T,thin_zero _,no_run_bound nr,fun _ hk => least (fun _ _ h => Or.inl h) hk,?_⟩
  intro i hi
  obtain ⟨F,hF,h⟩ := he i (p i)
  obtain ⟨t,x,hx,y,hy,hl,h1,h2⟩ := hi F hF
  obtain ⟨hd,hh⟩ := h x hx y hy hl
  have := hb' T (y-x) (Or.inr ⟨i,hd⟩) (by omega) (t+x) h1
    (by rwa [show t+x+(y-x)=t+y by omega])
  omega

def digitTests (M : ℕ) := {F | F ∈ tests M ∧ F ⊆ ternary}

theorem pair_digit (d : ℕ) : ∃ n x : ℕ, x ∈ fan 0 n ∧ x+d ∈ fan 0 n := by
  let n := 2*d
  have hn : (n:ℤ) < (3:ℤ)^n := by
    exact_mod_cast (Nat.lt_pow_self (n := n) (by decide : 1 < 3))
  obtain ⟨a,ha,b,hb,he⟩ := realize (Nat.zero_le n) d (by simp)
    (by omega) (by unfold n at *; omega)
  exact ⟨n,b,hb,by rwa [show b+d=a by omega]⟩

theorem jump_digits {T : Set ℕ} (ht : thick T) (m : ℕ) :
    ∃ n ≥ m, ∃ a ∈ fan m n, ∃ b ∈ fan m n,
    ∀ x ∈ fan 0 m, ∀ y ∈ fan 0 m, b+x < a+y ∧ (a+y)-(b+x) ∈ T := by
  let Q : ℕ := 3^m
  have hp : 0 < Q := Nat.pow_pos (by decide)
  obtain ⟨t,h⟩ := ht (4*Q)
  let w := t+2*Q
  let v := w-w%Q
  have hv : t+Q < v ∧ v ≤ t+2*Q := by
    have := Nat.mod_lt w hp
    unfold v w at *
    omega
  have hd : (3:ℤ)^m ∣ (v:ℤ) := by
    have hh : Q ∣ v := by
      have := Nat.mod_add_div w Q
      exact ⟨w/Q,by unfold v; omega⟩
    unfold Q at hh
    exact_mod_cast hh
  let n := m+2*v
  have hmn : m ≤ n := by unfold n; omega
  have hn : (n:ℤ) < (3:ℤ)^n := by
    exact_mod_cast (Nat.lt_pow_self (n := n) (by decide : 1 < 3))
  obtain ⟨a,ha,b,hb,he⟩ := realize hmn v hd (by omega) (by unfold n at *; omega)
  refine ⟨n,hmn,a,ha,b,hb,?_⟩
  intro x hx y hy
  have h1 : 2*x<Q := shortFan hx
  have h2 : 2*y<Q := shortFan hy
  exact ⟨by omega,h _ (by omega) (by omega)⟩

theorem together_digits {T F G : Set ℕ} (ht : thick T)
    {m : ℕ} (hf : F ⊆ fan 0 m) (hg : G ⊆ fan 0 m)
    (tF : trapped T F) (tG : trapped T G) :
    ∃ n : ℕ, ∃ W ⊆ fan 0 n, trapped T W ∧ W.ncard ≤ F.ncard+G.ncard ∧
      distances F ⊆ distances W ∧ distances G ⊆ distances W := by
  obtain ⟨n,hmn,a,ha,b,hb,h⟩ := jump_digits ht m
  have add {p x : ℕ} (hp : p ∈ fan m n) (hx : x ∈ fan 0 m) : p+x ∈ fan 0 n := by
    apply (splitFan hmn _).mpr
    exact ⟨p,by simpa using hp,x,hx,rfl⟩
  let W := shift b F ∪ shift a G
  refine ⟨n,W,?_,?_,?_,?_,?_⟩
  · rintro _ (⟨x,hx,rfl⟩|⟨x,hx,rfl⟩)
    · exact add hb (hf hx)
    · exact add ha (hg hx)
  · rintro _ (⟨x,hx,rfl⟩|⟨x,hx,rfl⟩) _ (⟨y,hy,rfl⟩|⟨y,hy,rfl⟩) l
    · change b+y-(b+x) ∈ T
      rw [Nat.add_sub_add_left]
      exact tF _ hx _ hy (Nat.lt_of_add_lt_add_left l)
    · exact (h x (hf hx) y (hg hy)).2
    · exact (not_lt.mpr (h y (hf hy) x (hg hx)).1.le l).elim
    · change a+y-(a+x) ∈ T
      rw [Nat.add_sub_add_left]
      exact tG _ hx _ hy (Nat.lt_of_add_lt_add_left l)
  · have := ncard_union_le (shift b F) (shift a G)
    rwa [shift_size, shift_size] at this
  · rintro d ⟨hd,x,hx,hy⟩
    exact ⟨hd,b+x,Or.inl ⟨_,hx,rfl⟩,Or.inl ⟨_,hy,(Nat.add_assoc _ _ _).symm⟩⟩
  · rintro d ⟨hd,x,hx,hy⟩
    exact ⟨hd,a+x,Or.inr ⟨_,hx,rfl⟩,Or.inr ⟨_,hy,(Nat.add_assoc _ _ _).symm⟩⟩

theorem digit_grow {T : Set ℕ} (ht : thick T) (d : ℕ) (hd : 0 < d)
    (M : ℕ) (h : ∀ i < M, d+i ∈ T) :
    ∃ n : ℕ, ∃ F ⊆ fan 0 n, F.ncard ≤ 2*M ∧ trapped T F ∧
      ∀ i < M, d+i ∈ distances F := by
  induction M with
  | zero => exact ⟨0,∅,empty_subset _,by simp,by simp [trapped],by simp⟩
  | succ M ih =>
    obtain ⟨k,F,hF,hb,tF,hw⟩ := ih (fun i hi => h i (by omega))
    obtain ⟨l,x,hx,hy⟩ := pair_digit (d+M)
    let G : Set ℕ := {x,x+(d+M)}
    have hg : G ⊆ fan 0 l := by
      exact insert_subset hx (singleton_subset_iff.mpr hy)
    have tG : trapped T G := by
      intro a ha b hb' he
      simp only [G, mem_insert_iff, mem_singleton_iff] at ha hb'
      rw [show b-a=d+M by omega]
      exact h M (by omega)
    have hgc : G.ncard ≤ 2 := by
      simpa using ncard_insert_le x ({x+(d+M)} : Set ℕ)
    have hf' : F ⊆ fan 0 (max k l) := fun _ hz => fan_expand (hF hz) (le_max_left _ _)
    have hg' : G ⊆ fan 0 (max k l) := fun _ hz => fan_expand (hg hz) (le_max_right _ _)
    obtain ⟨n,W,hW,tW,hwc,h1,h2⟩ := together_digits ht hf' hg' tF tG
    refine ⟨n,W,hW,by omega,tW,?_⟩
    intro i hi
    by_cases he : i=M
    · subst i
      exact h2 ⟨by omega,x,by simp [G],by simp [G]⟩
    exact h1 (hw i (by omega))

theorem digit_finite {M : ℕ} (hm : 0 < M) : finiteTests (digitTests M) :=
  fun _ h => small_test hm _ h.1

theorem digit_accepts {M : ℕ} (A : Set ℕ) (h : bound M A) : two A (digitTests M) :=
  fun F hf => accepts A h F hf.1

theorem digit_succeeds {M : ℕ} (hm : 0 < M) :
    ∀ A : Set ℕ, two A (digitTests M) → HasBoundedGaps (D_A A) := by
  apply (exactly (digitTests M) (digit_finite hm)).mpr
  intro T ht
  obtain ⟨t,h⟩ := ht M
  obtain ⟨k,F,hs',hb,hs,hF⟩ := digit_grow ht (t+1) (by omega) M
    (fun i hi => h _ (by omega) (by omega))
  have hf := (fan_finite 0 k).subset hs'
  obtain ⟨a,ha,b,hb',hlab,he⟩ := endpoints hf
    ((small_test hm F ⟨hf,hb,t+1,by omega,hF⟩).2)
  refine ⟨b-a,?_⟩
  intro N
  let n := k+N
  let q := 3^n
  have large : n < q := Nat.lt_pow_self (by decide : 1 < 3)
  have sq : ∀ x ∈ F, q+x ∈ shift q F := fun _ hx => ⟨_,hx,rfl⟩
  have digs : shift q F ⊆ ternary := by
    rintro _ ⟨x,hx,rfl⟩
    refine ⟨n+1,x,?_,Or.inr ⟨Nat.zero_le _,rfl⟩⟩
    exact fan_expand (hs' hx) (by unfold n; omega)
  refine ⟨shift q F,⟨⟨hf.image _,by rwa [shift_size],t+1,by omega,?_⟩,digs⟩,q+a,sq a ha,q+b,
    sq b hb',by omega,by omega,by unfold n at *; omega,?_,?_⟩
  · intro i hi
    obtain ⟨hd,x,hx,hy⟩ := hF i hi
    exact ⟨hd,q+x,sq _ hx,by rw [Nat.add_assoc]; exact sq _ hy⟩
  · rintro _ ⟨x,hx,rfl⟩
    have := he _ hx
    change q+a ≤ q+x ∧ q+x ≤ q+b
    omega
  · rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ l
    change q+x < q+y at l
    change (q+y)-(q+x) ∈ T
    rw [show (q+y)-(q+x)=y-x by omega]
    exact hs x hx y hy (by omega)

/-- Necessary and sufficient on arbitrary sets, using only
zero-one ternary samples. -/
theorem digit_iff (A : Set ℕ) :
    HasBoundedGaps (D_A A) ↔ ∃ M : ℕ, 0 < M ∧ two A (digitTests M) := by
  constructor
  · rintro ⟨M,hm,h⟩
    exact ⟨M,hm,digit_accepts A h⟩
  · rintro ⟨_,hm,h⟩
    exact digit_succeeds hm A h

def togetherTest {ι : Type} (A : ι → Set ℕ) (M : ℕ) :=
  ∀ F ∈ digitTests M, ∃ x ∈ F, ∃ y ∈ F, x < y ∧
    ∀ i, ∃ t : ℕ, t+x ∈ A i ∧ t+y ∈ A i

theorem joint_iff {ι : Type} (A : ι → Set ℕ) :
    HasBoundedGaps (joint A) ↔ ∃ M : ℕ, 0 < M ∧ togetherTest A M := by
  constructor
  · rintro ⟨M,hm,h⟩
    refine ⟨M,hm,?_⟩
    rintro F ⟨⟨_,_,d,_,hd⟩,_⟩
    obtain ⟨z,hz,h1,h2⟩ := h d
    let j := (z-d).toNat
    have he : z = ((d+j:ℕ):ℤ) := by unfold j; omega
    obtain ⟨p,x,hx,hy⟩ := hd j (by unfold j; omega)
    refine ⟨x,hx,_,hy,by omega,?_⟩
    intro i
    obtain ⟨a,b,ha,hb,_,hbx,hz'⟩ := (mem_iff _ _).mp (hz i) x
    exact ⟨b-x,by rwa [show b-x+x=b by omega],
      by rwa [show b-x+(x+(d+j))=a by omega]⟩
  rintro ⟨M,hm,h⟩
  by_contra hn
  let T := joined (missing A)
  have ht := (obstruction A).mp hn
  have limits : ∀ d ∈ T, ∃ N : ℕ, ∀ x > N,
      ¬∀ i, ∃ a : ℕ, a+x ∈ A i ∧ a+(x+d) ∈ A i := by
    rintro d ⟨i,hi⟩
    obtain ⟨b,hb⟩ := cutoffs (A i)
    refine ⟨b d,?_⟩
    intro x hx hh
    obtain ⟨a,ha,ha'⟩ := hh i
    have := hb d hi (a+x) ha (by rwa [Nat.add_assoc])
    omega
  choose! b hb using limits
  have hh := (exactly (digitTests M) (digit_finite hm)).mp (digit_succeeds hm) T ht
  obtain ⟨F,hF,hg⟩ := (span_iff (digit_finite hm) T).mpr hh b
  obtain ⟨x,hx,y,hy,l,hi⟩ := h F hF
  obtain ⟨hd,hb'⟩ := hg _ hx _ hy l
  exact hb _ hd x hb' (by rwa [show x+(y-x)=y by omega])

/-- The parameter need not bound gaps for the admitted input. -/
theorem arbitrary_gap (K : ℕ) :
    ∃ A : Set ℕ, BanachZero A ∧ two A (tests 2) ∧ ¬bound K A := by
  let L := K+2
  let T := Ico L (2*L)
  refine ⟨thin T,thin_zero _,?_,?_⟩
  · rintro F ⟨_,_,d,hd,h⟩
    have hex : ∃ x ∈ F, ∃ y ∈ F, x < y ∧ y-x ∉ T := by
      by_contra hn
      have ht : trapped T F := fun _ hx _ hy hl =>
        Classical.byContradiction fun hm => hn ⟨_,hx,_,hy,hl,hm⟩
      obtain ⟨_,x,hx,hx'⟩ := h 0 (by decide)
      obtain ⟨_,y,hy,hy'⟩ := h 1 (by decide)
      have hs : ∀ a ∈ F, ∀ b ∈ F, a < b → L ≤ b-a ∧ b-a < 2*L :=
        fun _ ha _ hb hl => ht _ ha _ hb hl
      have := hs _ hx _ hx' (by omega)
      rcases lt_trichotomy x y with he | he | he
      · have := hs _ hx _ hy he
        have := hs _ hx _ hy' (by omega)
        omega
      · have := hs _ hx' _ hy' (by omega)
        unfold L at *
        omega
      · have := hs _ hy _ hx he
        have := hs _ hy _ hx' (by omega)
        omega
    obtain ⟨x,hx,y,hy,hl,hn⟩ := hex
    obtain ⟨a,ha,ha',ha''⟩ := put_pair (fun _ => 0) (by omega : 0 < y-x)
      (show y-x ∈ T → x ≤ 0 from fun ht => (hn ht).elim)
    exact ⟨a-x,x,hx,y,hy,hl,by rw [show a-x+x=a by omega];exact ha',
      by rw [show a-x+y=a+(y-x) by omega];exact ha''⟩
  · intro h
    obtain ⟨s,hs,h1,h2⟩ := h L
    have he : s.toNat ∈ T := by
      rw [show T=Ico L (2*L) from rfl,mem_Ico]
      unfold L at *
      omega
    apply avoids (fun _ => 0) (by unfold L at *;omega : 0 < s.toNat) he
    rwa [show (s.toNat:ℤ)=s by omega]

theorem C_eq : C = ternary := by
  ext x
  constructor
  · rintro ⟨E,rfl⟩
    obtain ⟨n,hn⟩ := E.finite_toSet.bddAbove
    exact ⟨n+1,fan_of_digits E _ (fun i hi => Nat.lt_succ_of_le (hn hi))⟩
  · rintro ⟨n,h⟩
    obtain ⟨E,_,he⟩ := digits_of_fan h
    exact ⟨E,he⟩

theorem eligible_iff (M : ℕ) (F : Set ℕ) : eligible M F ↔ F ∈ digitTests M := by
  unfold eligible
  rw [C_eq]
  constructor
  · rintro ⟨hf,hc,hn,d,hd,h⟩
    exact ⟨⟨hf,hn,d,hd,fun i hi => ⟨by omega,h i hi⟩⟩,hc⟩
  · rintro ⟨⟨hf,hn,d,hd,h⟩,hc⟩
    exact ⟨hf,hc,hn,d,hd,fun i hi => (h i hi).2⟩

theorem sharp (M K : ℕ) (hm : 0 < M) :
    (∃ P : ℕ → Set (Set ℕ),
      (∀ i, ∀ F ∈ P i, F.Finite ∧ 2 ≤ F.ncard ∧ F.ncard ≤ K) ∧
      (∀ i, ∀ A, two A (P i) → HasBoundedGaps (D_A A)) ∧
      ∀ A, BanachZero A → bound M A → (∀ k < M, ¬bound k A) →
          ∃ i, two A (P i)) ↔ 2*M ≤ K := by
  constructor
  · rintro ⟨P,hf,hs,h⟩
    by_contra! hK
    obtain ⟨A,hz,hb,hl,hn⟩ := diagonalize M P
      (fun i F he => ⟨(hf i F he).1,(hf i F he).2.1⟩) hs
      (fun i F he => lt_of_le_of_lt (hf i F he).2.2 hK)
    obtain ⟨i,hi⟩ := h A hz hb hl
    exact hn i hi
  intro hK
  refine ⟨fun _ => digitTests M,?_,fun _ => digit_succeeds hm,?_⟩
  · intro _ F he
    have hu := digit_finite hm F he
    exact ⟨hu.1,hu.2,he.1.2.1.trans hK⟩
  · intro A _ h _
    exact ⟨0,digit_accepts _ h⟩

end Probe

theorem erdos_332_exact (A : Set ℕ) : erdos_332.answer A ↔ HasBoundedGaps (D_A A) := by
  rw [digit_iff]
  constructor
  · rintro ⟨M,hm,h⟩
    refine ⟨M,hm,?_⟩
    intro F he
    obtain ⟨hf,hc,hn,hr⟩ := (eligible_iff _ _).mpr he
    exact h F hf hn (fun _ hx => hc hx) hr
  · rintro ⟨M,hm,h⟩
    refine ⟨M,hm,?_⟩
    intro F hf hn hc hr
    exact h F ((eligible_iff _ _).mp ⟨hf,fun _ hx => hc _ hx,hn,hr⟩)

theorem erdos_332 (A : Set ℕ) : erdos_332.answer A → HasBoundedGaps (D_A A) := by
  exact (erdos_332_exact A).mp

theorem erdos_332_common {ι : Type} (A : ι → Set ℕ) :
    HasBoundedGaps {z | ∀ i, z ∈ D_A (A i)} ↔
    ∃ M : ℕ, 0 < M ∧ ∀ F : Set ℕ, eligible M F →
      ∃ x ∈ F, ∃ y ∈ F, x < y ∧ ∀ i, ∃ t : ℕ, t+x ∈ A i ∧ t+y ∈ A i := by
  simp only [eligible_iff]
  exact joint_iff A

theorem erdos_332_cost (M K : ℕ) (hm : 0 < M) :
    let passes := fun (A : Set ℕ) (P : Set (Set ℕ)) =>
      ∀ F ∈ P, ∃ t : ℕ, ∃ x ∈ F, ∃ y ∈ F, x < y ∧ t+x ∈ A ∧ t+y ∈ A
    let gap := fun (m : ℕ) (A : Set ℕ) =>
      ∀ z : ℤ, ∃ d ∈ D_A A, z ≤ d ∧ d < z+(m:ℤ)
    (∃ P : ℕ → Set (Set ℕ),
      (∀ i, ∀ F ∈ P i, F.Finite ∧ 2 ≤ F.ncard ∧ F.ncard ≤ K) ∧
      (∀ i, ∀ A, passes A (P i) → HasBoundedGaps (D_A A)) ∧
      ∀ A, (∀ l : ℕ, ∃ n : ℕ, ∀ N ≥ n, ∀ z : ℕ, l * (A ∩ Ico z (z+N)).ncard ≤ N) →
        gap M A → (∀ k < M, ¬gap k A) → ∃ i, passes A (P i)) ↔ 2*M ≤ K := by
  exact sharp M K hm

theorem erdos_332_coverage (M : ℕ) (hm : 0 < M) :
    (∀ A : Set ℕ, (∀ z : ℤ, ∃ s ∈ D_A A, z ≤ s ∧ s < z+(M:ℤ)) →
      ∀ F : Set ℕ, eligible M F →
        ∃ t : ℕ, ∃ x ∈ F, ∃ y ∈ F, x < y ∧ t+x ∈ A ∧ t+y ∈ A) ∧
    (∀ A : Set ℕ, (∀ F : Set ℕ, eligible M F →
        ∃ t : ℕ, ∃ x ∈ F, ∃ y ∈ F, x < y ∧ t+x ∈ A ∧ t+y ∈ A) →
      HasBoundedGaps (D_A A)) := by
  simp only [eligible_iff]
  exact ⟨fun A => digit_accepts A,digit_succeeds hm⟩

theorem erdos_332_unbounded (K : ℕ) :
    ∃ A : Set ℕ, BanachZero A ∧
      (∀ F : Set ℕ, eligible 2 F →
        ∃ t : ℕ, ∃ x ∈ F, ∃ y ∈ F, x < y ∧ t+x ∈ A ∧ t+y ∈ A) ∧
      ¬∀ z : ℤ, ∃ d ∈ D_A A, z ≤ d ∧ d < z+(K:ℤ) := by
  obtain ⟨A,hz,h,hn⟩ := arbitrary_gap K
  exact ⟨A,hz,fun F hf => h F ((eligible_iff _ _).mp hf).1,hn⟩

theorem erdos_332_catalogue : BanachZero C ∧
    ∀ x ∈ C, ∀ y ∈ C, ∀ z ∈ C, x+z=2*y → x=y := by
  rw [C_eq]
  exact ⟨sparse (Subset.refl _),no_three (Subset.refl _)⟩

theorem erdos_332_uniform (A : Set ℕ) : uniformCondition A → HasBoundedGaps (D_A A) := by
  intro a
  obtain ⟨H,hh,hs⟩ := successes a
  have late := sample_late hs (q := 0) (fun N => ⟨N,le_rfl,trivial,rfl⟩)
  exact force (flip A) (sample_bound late le_rfl)

theorem erdos_332_simultaneous {ι : Type} [Finite ι] (A : ι → Set ℕ)
    (h : ∀ i, uniformCondition (A i)) :
    HasBoundedGaps {z | ∀ i, z ∈ D_A (A i)} := by
  apply simultaneous
  intro i
  obtain ⟨H,_,hs⟩ := successes (h i)
  exact ⟨0,H,sample_late hs (fun N => ⟨N,le_rfl,trivial,rfl⟩)⟩

theorem erdos_332_strict :
    ((∀ A : Set ℕ, (¬∀ K : ℕ, ∃ L : ℕ, ∀ N ≥ L, ∀ z : ℕ,
       K * (A ∩ Ico z (z+N)).ncard ≤ N) → uniformCondition A)) ∧
    (∃ A : Set ℕ, uniformCondition A ∧
      (∀ K : ℕ, ∃ L : ℕ, ∀ N ≥ L, ∀ z : ℕ, K * (A ∩ Ico z (z+N)).ncard ≤ N) ∧
      ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, x+z=2*y → x=y) := by
  exact ⟨positive_passes, Patch.ternary, sparse_passes⟩

/-- A classification of systems of demands. In the negative direction all sets
in the counterexample can have zero upper Banach density. -/
theorem erdos_332_all_samples {ι : Type} (P : ι → Set (Set ℕ))
    (hf : ∀ i, ∀ F ∈ P i, F.Finite ∧ 2 ≤ F.ncard) :
    let tests := fun (A : ι → Set ℕ) => ∀ i, ∀ F ∈ P i,
      ∃ t : ℕ, ∃ x ∈ F, ∃ y ∈ F, x < y ∧ t+x ∈ A i ∧ t+y ∈ A i
    let sufficient := ∀ A : ι → Set ℕ, tests A →
      HasBoundedGaps {z | ∀ i, z ∈ D_A (A i)}
    let spans := ∀ T : ι → Set ℕ,
      (∀ M : ℕ, ∃ t : ℕ, ∀ d : ℕ, t < d → d ≤ t+M → ∃ i, d ∈ T i) →
      ∃ i, ∃ d : ℕ, ∀ N, ∃ F ∈ P i, ∃ a ∈ F, ∃ b ∈ F, a < b ∧ b-a = d ∧ N < a ∧
        (∀ x ∈ F, a ≤ x ∧ x ≤ b) ∧ ∀ x ∈ F, ∀ y ∈ F, x < y → y-x ∈ T i
    (sufficient ↔ spans) ∧
      (¬spans → ∃ A : ι → Set ℕ, tests A ∧
        (∀ i, ∀ K : ℕ, ∃ L : ℕ, ∀ N ≥ L, ∀ z : ℕ,
          K * (A i ∩ Ico z (z+N)).ncard ≤ N) ∧
        ¬HasBoundedGaps {z | ∀ i, z ∈ D_A (A i)}) := by
  intro tests sufficient spans
  have main : sufficient ↔ spans := Patch.span_classification P hf
  refine ⟨main, fun bad => ?_⟩
  have neg : ¬Patch.law P := fun good => bad (main.mp ((Patch.universal P).mpr good))
  obtain ⟨A,ha,gap⟩ := Patch.law_counter neg
  exact ⟨A,fun i => (ha i).1,fun i => (ha i).2,gap⟩

end
end Erdos332
