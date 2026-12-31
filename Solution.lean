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
# Two hits on a translate of every finite ternary sample

A sufficient condition for Erdős problem 332. It follows from positive
upper Banach density and also holds on a progression-free example of
zero upper Banach density. There is a simultaneous version. The last
target classifies arbitrary systems of two-hit demands and gives sparse
counterexamples whenever the sufficiency test fails.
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

/-- A single size H, with a possibly different shift for every sample.
The test uses only memberships, never the set of recurring differences. -/
def erdos_332.answer (A : Set ℕ) : Prop :=
  ∃ H ≥ 2, ∀ F : Set ℕ, F.Finite → F.ncard = H →
    (∀ x ∈ F, ∃ E : Finset ℕ, x = ∑ i ∈ E, (3:ℕ)^i) →
    ∃ t : ℕ, ∃ x ∈ F, ∃ y ∈ F, x < y ∧ t+x ∈ A ∧ t+y ∈ A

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

def BanachZero (A : Set ℕ) : Prop :=
  ∀ K : ℕ, ∃ L : ℕ, ∀ N ≥ L, ∀ z : ℕ, K * (A ∩ Ico z (z + N)).ncard ≤ N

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

theorem positive_passes (A : Set ℕ) (hd : ¬BanachZero A) : erdos_332.answer A := by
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

theorem successes {A : Set ℕ} (a : erdos_332.answer A) :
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
    erdos_332.answer ternary ∧ BanachZero ternary ∧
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

theorem erdos_332 (A : Set ℕ) : erdos_332.answer A → HasBoundedGaps (D_A A) := by
  intro a
  obtain ⟨H,hh,hs⟩ := successes a
  have late := sample_late hs (q := 0) (fun N => ⟨N,le_rfl,trivial,rfl⟩)
  exact force (flip A) (sample_bound late le_rfl)

theorem erdos_332_simultaneous {ι : Type} [Finite ι] (A : ι → Set ℕ)
    (h : ∀ i, erdos_332.answer (A i)) :
    HasBoundedGaps {z | ∀ i, z ∈ D_A (A i)} := by
  apply simultaneous
  intro i
  obtain ⟨H,_,hs⟩ := successes (h i)
  exact ⟨0,H,sample_late hs (fun N => ⟨N,le_rfl,trivial,rfl⟩)⟩

theorem erdos_332_strict :
    ((∀ A : Set ℕ, (¬∀ K : ℕ, ∃ L : ℕ, ∀ N ≥ L, ∀ z : ℕ,
       K * (A ∩ Ico z (z+N)).ncard ≤ N) → erdos_332.answer A)) ∧
    (∃ A : Set ℕ, erdos_332.answer A ∧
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
