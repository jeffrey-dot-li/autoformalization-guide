/-
Copyright (c) 2026 Jeffrey Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeffrey Li
-/
module

public import AutoformalizationGuide.CaseStudy.CubicalSites.ExtendedCanonicalFormCounterexample

/-!
# The map of a strictly monotone connection word

A connection word whose indices strictly decrease in application order (the words `γ`
of Grandis–Mauri eq. (37)) computes, in each output coordinate, a right-nested chain
`tₛ ⊙ (tₛ₊₁ ⊙ (⋯ ⊙ tₑ))` over a block `[s, e]` of consecutive inputs. The block ends
at the first input that is not an index of the word. This file proves that closed form
(`ConnectionWord.toOrderHom_apply_eq_chainVal`), and reads off two facts about the
order of the inputs that survive a permutation of the inputs:

* `ConnectionWord.lt_of_precedes`: if `Precedes γ a b`, then `a < b`;
* `ConnectionWord.precedes_of_not_isBlockSwap`: if `(i, i + 1)` is not a generator
  of `Sₚ(j, α)` (condition (35)), then `Precedes γ i (i + 1)`.

`Precedes` is defined from the map alone, so it is transported by a permutation of
the inputs (`precedes_comp_perm`). These facts drive the uniqueness half of
Theorem 8.1 in `ExtendedCanonicalForm.lean`.
-/

@[expose] public section

open CategoryTheory

namespace AutoformalizationGuide.CaseStudy.CubicalSites

namespace Cubical

/-!
## Order invariants of a cube map
-/

/-- Output `k` of `g` depends on input `a`. -/
def DependsAt {p q : Dim} (g : Cube p → Cube q) (k : Fin q) (a : Fin p) : Prop :=
  ∃ x y : Cube p, (∀ j, j ≠ a → x j = y j) ∧ g x k ≠ g y k

/-- Fixing input `a` to a suitable value makes `g` independent of input `b`. -/
def Kills {p q : Dim} (g : Cube p → Cube q) (a b : Fin p) : Prop :=
  ∃ v : Fin 2, ∀ x y : Cube p, x a = v → y a = v → (∀ j, j ≠ b → x j = y j) → g x = g y

/-- Input `a` comes before input `b` in a way that `g` detects: either `a` feeds an
earlier output than `b`, or `a` kills `b` but not conversely. -/
def Precedes {p q : Dim} (g : Cube p → Cube q) (a b : Fin p) : Prop :=
  (∃ k k' : Fin q, k < k' ∧ DependsAt g k a ∧ DependsAt g k' b) ∨
    (Kills g a b ∧ ¬Kills g b a)

lemma dependsAt_comp_perm {p q : Dim} (g : Cube p → Cube q) (τ : Equiv.Perm (Fin p))
    (k : Fin q) (a : Fin p) :
    DependsAt (fun x => g (x ∘ τ)) k a ↔ DependsAt g k (τ.symm a) := by
  constructor
  · rintro ⟨x, y, hxy, hne⟩
    refine ⟨x ∘ τ, y ∘ τ, fun j hj => hxy _ fun h => hj ?_, hne⟩
    rw [← h, Equiv.symm_apply_apply]
  · rintro ⟨x, y, hxy, hne⟩
    refine ⟨x ∘ τ.symm, y ∘ τ.symm, fun j hj => hxy _ (τ.symm.injective.ne hj), ?_⟩
    simpa [Function.comp_def] using hne

lemma kills_comp_perm {p q : Dim} (g : Cube p → Cube q) (τ : Equiv.Perm (Fin p))
    (a b : Fin p) :
    Kills (fun x => g (x ∘ τ)) a b ↔ Kills g (τ.symm a) (τ.symm b) := by
  constructor
  · rintro ⟨v, hv⟩
    refine ⟨v, fun x y hx hy hxy => ?_⟩
    have h := hv (x ∘ τ.symm) (y ∘ τ.symm) hx hy
      fun j hj => hxy _ (τ.symm.injective.ne hj)
    simpa [Function.comp_def] using h
  · rintro ⟨v, hv⟩
    refine ⟨v, fun x y hx hy hxy => hv (x ∘ τ) (y ∘ τ) (by simpa using hx) (by simpa using hy)
      fun j hj => hxy _ fun h => hj ?_⟩
    rw [← h, Equiv.symm_apply_apply]

lemma precedes_comp_perm {p q : Dim} (g : Cube p → Cube q) (τ : Equiv.Perm (Fin p))
    (a b : Fin p) :
    Precedes (fun x => g (x ∘ τ)) a b ↔ Precedes g (τ.symm a) (τ.symm b) := by
  simp only [Precedes, dependsAt_comp_perm, kills_comp_perm]

/-!
## Chains
-/

lemma connectionOp_left_unit (α y : Fin 2) : connectionOp α α y = y := by
  revert α y
  decide

/-- `1 - α` is absorbing for the connection operation with unit `α`. -/
lemma connectionOp_absorb (α y : Fin 2) : connectionOp α (1 - α) y = 1 - α := by
  revert α y
  decide

lemma eq_of_ne_one_sub {t α : Fin 2} (h : t ≠ 1 - α) : t = α := by
  revert t α
  decide

lemma eq_one_sub_of_ne {α β : Fin 2} (h : α ≠ β) : α = 1 - β := by
  revert α β
  decide

lemma eq_some_getD {o : Option (Fin 2)} (h : o.isSome) : o = some (o.getD 0) := by
  cases o <;> simp_all

/-- The chain `x_j ⊙ (x_{j+1} ⊙ (⋯ ⊙ x_e))`, where `e` is the first position at or after
`j` that has no weight, and `⊙` at position `i` is the connection operation of weight
`w i`. -/
def chainVal {p : Dim} (w : ℕ → Option (Fin 2)) (x : Cube p) (j : Fin p) : Fin 2 :=
  if h : (j : ℕ) + 1 < p then
    (w j).elim (x j) fun α => connectionOp α (x j) (chainVal w x ⟨j + 1, h⟩)
  else x j
termination_by p - j

/-- Position `a` lies in the block that starts at `s`: every position from `s` to just
before `a` has a weight. -/
def InBlock (w : ℕ → Option (Fin 2)) (s a : ℕ) : Prop :=
  s ≤ a ∧ ∀ m, s ≤ m → m < a → (w m).isSome

/-- Position `s` starts a block: it is `0`, or the position before it has no weight. -/
def IsBlockStart (w : ℕ → Option (Fin 2)) (s : ℕ) : Prop :=
  s = 0 ∨ w (s - 1) = none

/-- A position lies in at most one block. -/
lemma inBlock_unique {w : ℕ → Option (Fin 2)} {s s' a : ℕ} (hs : IsBlockStart w s)
    (hs' : IsBlockStart w s') (h : InBlock w s a) (h' : InBlock w s' a) : s = s' := by
  -- If `s < s'`, the position `s' - 1` has no weight but lies inside the block of `s`.
  have key : ∀ {s s'}, IsBlockStart w s' → InBlock w s a → InBlock w s' a → ¬s < s' := by
    intro s s' hs' h h' hlt
    have hw := h.2 (s' - 1) (by omega) (by have := h'.1; omega)
    rw [hs'.resolve_left (by omega)] at hw
    simp at hw
  rcases lt_trichotomy s s' with hlt | heq | hlt
  · exact absurd hlt (key hs' h h')
  · exact heq
  · exact absurd hlt (key hs h' h)

section Chain

variable {p : Dim} {w : ℕ → Option (Fin 2)}

lemma chainVal_of_none (x : Cube p) {j : Fin p} (hj : w j = none) : chainVal w x j = x j := by
  rw [chainVal]
  split_ifs <;> simp [hj]

lemma chainVal_of_some (x : Cube p) {j : Fin p} {α : Fin 2} (hj : w j = some α)
    (h : (j : ℕ) + 1 < p) :
    chainVal w x j = connectionOp α (x j) (chainVal w x ⟨j + 1, h⟩) := by
  rw [chainVal, dite_eq_left h, hj]
  rfl

variable (hw : ∀ i, (w i).isSome → i + 1 < p)
include hw

/-- A chain reads only the positions of its own block. -/
lemma chainVal_congr {x y : Cube p} (j : Fin p)
    (h : ∀ a : Fin p, InBlock w j a → x a = y a) : chainVal w x j = chainVal w y j := by
  have hjj : InBlock w j j := ⟨le_rfl, fun m h1 h2 => absurd h2 (by omega)⟩
  rcases hwj : w j with _ | α
  · rw [chainVal_of_none x hwj, chainVal_of_none y hwj, h j hjj]
  · have hj : (j : ℕ) + 1 < p := hw j (by simp [hwj])
    have hrec : chainVal w x ⟨j + 1, hj⟩ = chainVal w y ⟨j + 1, hj⟩ := by
      refine chainVal_congr ⟨j + 1, hj⟩ fun a ha => h a ⟨?_, fun m h1 h2 => ?_⟩
      · exact le_trans (Nat.le_succ _) ha.1
      · rcases (show (j : ℕ) = m ∨ (j : ℕ) + 1 ≤ m by omega) with rfl | h1'
        · simp [hwj]
        · exact ha.2 m h1' h2
    rw [chainVal_of_some x hwj hj, chainVal_of_some y hwj hj, h j hjj, hrec]
termination_by p - j

/-- A chain is determined by the positions before a cut and the chain after it. -/
lemma chainVal_cut {x y : Cube p} (j b : Fin p) (hb : InBlock w j b)
    (hagree : ∀ m : Fin p, (j : ℕ) ≤ m → (m : ℕ) < b → x m = y m)
    (hcut : chainVal w x b = chainVal w y b) : chainVal w x j = chainVal w y j := by
  rcases eq_or_lt_of_le hb.1 with hjb | hjb
  · rwa [Fin.ext hjb]
  · obtain ⟨α, hα⟩ := Option.isSome_iff_exists.mp (hb.2 j le_rfl hjb)
    have hj : (j : ℕ) + 1 < p := hw j (by simp [hα])
    have hv : ((⟨j + 1, hj⟩ : Fin p) : ℕ) = j + 1 := rfl
    have hrec := chainVal_cut ⟨j + 1, hj⟩ b ⟨hjb, fun m h1 h2 => hb.2 m (by omega) h2⟩
      (fun m h1 h2 => hagree m (by omega) h2) hcut
    rw [chainVal_of_some x hα hj, chainVal_of_some y hα hj, hagree j le_rfl hjb, hrec]
termination_by (b : ℕ) - j

/-- Positions at the unit of their operation drop out of a chain. -/
lemma chainVal_prefix (x : Cube p) (j b : Fin p) (hb : InBlock w j b)
    (hunit : ∀ m : Fin p, (j : ℕ) ≤ m → (m : ℕ) < b → w m = some (x m)) :
    chainVal w x j = chainVal w x b := by
  rcases eq_or_lt_of_le hb.1 with hjb | hjb
  · rw [Fin.ext hjb]
  · have hα := hunit j le_rfl hjb
    have hj : (j : ℕ) + 1 < p := hw j (by simp [hα])
    have hv : ((⟨j + 1, hj⟩ : Fin p) : ℕ) = j + 1 := rfl
    rw [chainVal_of_some x hα hj, connectionOp_left_unit]
    exact chainVal_prefix x ⟨j + 1, hj⟩ b ⟨hjb, fun m h1 h2 => hb.2 m (by omega) h2⟩
      fun m h1 h2 => hunit m (by omega) h2
termination_by (b : ℕ) - j

/-- A chain takes every value, without changing the positions before it. -/
lemma chainVal_surj (x : Cube p) (j : Fin p) (t : Fin 2) :
    ∃ x' : Cube p, (∀ m : Fin p, (m : ℕ) < j → x' m = x m) ∧ chainVal w x' j = t := by
  have hne : ∀ m : Fin p, (m : ℕ) < j → m ≠ j := fun m hm h => by subst h; omega
  rcases hwj : w j with _ | α
  · exact ⟨Function.update x j t, fun m hm => Function.update_of_ne (hne m hm) _ _,
      by rw [chainVal_of_none _ hwj, Function.update_self]⟩
  have hj : (j : ℕ) + 1 < p := hw j (by simp [hwj])
  by_cases ht : t = 1 - α
  · -- Put the absorbing value at `j`.
    refine ⟨Function.update x j t, fun m hm => Function.update_of_ne (hne m hm) _ _, ?_⟩
    rw [chainVal_of_some _ hwj hj, Function.update_self, ht, connectionOp_absorb]
  · -- Put the unit at `j`, and the value `t` on the rest of the chain.
    obtain rfl := eq_of_ne_one_sub ht
    obtain ⟨x'', hx'', hval⟩ := chainVal_surj x ⟨j + 1, hj⟩ t
    refine ⟨Function.update x'' j t, fun m hm => ?_, ?_⟩
    · rw [Function.update_of_ne (hne m hm)]
      exact hx'' m (by simp only; omega)
    · rw [chainVal_of_some _ hwj hj, Function.update_self, connectionOp_left_unit, ← hval]
      refine chainVal_congr hw ⟨j + 1, hj⟩ fun a ha => Function.update_of_ne ?_ _ _
      rintro rfl
      have := ha.1
      simp only at this
      omega
termination_by p - j

/-- The witness for a dependence: with units before `a`, and the rest of the chain at
the unit of `a`, the chain from `s` returns the value at `a`. -/
lemma chainVal_update_eq (s a : Fin p) (hsa : InBlock w s a) (x : Cube p)
    (hpre : ∀ m : Fin p, (s : ℕ) ≤ m → (m : ℕ) < a → w m = some (x m))
    (hnext : ∀ ω (h : (a : ℕ) + 1 < p), w a = some ω → chainVal w x ⟨a + 1, h⟩ = ω)
    (v : Fin 2) : chainVal w (Function.update x a v) s = v := by
  rw [chainVal_prefix hw _ s a hsa fun m h1 h2 => by
    rw [Function.update_of_ne (Fin.ne_of_val_ne (by omega))]
    exact hpre m h1 h2]
  rcases hwa : w a with _ | ω
  · rw [chainVal_of_none _ hwa, Function.update_self]
  · have ha1 : (a : ℕ) + 1 < p := hw a (by simp [hwa])
    have hrest : chainVal w (Function.update x a v) ⟨a + 1, ha1⟩ = chainVal w x ⟨a + 1, ha1⟩ :=
      chainVal_congr hw _ fun b hb => Function.update_of_ne (by
        rintro rfl
        have := hb.1
        simp only at this
        omega) _ _
    rw [chainVal_of_some _ hwa ha1, Function.update_self, hrest, hnext ω ha1 hwa,
      connectionOp_right_unit]

end Chain

/-!
## The closed form of a strict word
-/

lemma KConnectionLettersCanonical.tail {a : ℕ × Fin 2} {l : List (ℕ × Fin 2)}
    (h : KConnectionLettersCanonical (a :: l)) : KConnectionLettersCanonical l := by
  cases l with
  | nil => trivial
  | cons b l => exact h.2

/-- In a strictly decreasing letter list, every later index is below the head. -/
lemma KConnectionLettersCanonical.lt_of_lookup_isSome {a : ℕ × Fin 2}
    {l : List (ℕ × Fin 2)} (h : KConnectionLettersCanonical (a :: l)) {i : ℕ}
    (hi : (l.lookup i).isSome) : i < a.1 := by
  induction l generalizing a with
  | nil => simp at hi
  | cons b l ih =>
      rw [List.lookup_cons] at hi
      split at hi
      · rename_i hib
        rw [beq_iff_eq] at hib
        exact hib ▸ h.1
      · exact (ih h.2 hi).trans h.1

lemma ConnectionWord.weight_cons {n m : Dim} (a : Fin n) (α : Fin 2)
    (rest : ConnectionWord n m) (i : ℕ) :
    (ConnectionWord.cons a α rest).weight i = if i = a then some α else rest.weight i := by
  simp only [ConnectionWord.weight, ConnectionWord.letters, List.lookup_cons]
  split <;> simp_all

lemma ConnectionWord.weight_nil (n : Dim) (i : ℕ) : (ConnectionWord.nil n).weight i = none :=
  rfl

lemma ConnectionWord.weight_isSome_lt {p q : Dim} (γ : ConnectionWord p q) {i : ℕ}
    (h : (γ.weight i).isSome) : i + 1 < p := by
  induction γ with
  | nil n => simp [ConnectionWord.weight_nil] at h
  | @cons n m a α rest ih =>
      rw [ConnectionWord.weight_cons] at h
      split_ifs at h with hia
      · have := a.isLt
        omega
      · have := ih h
        omega

lemma ConnectionWord.weight_valid {p q : Dim} (γ : ConnectionWord p q) :
    ∀ i, (γ.weight i).isSome → i + 1 < p :=
  fun _ h => γ.weight_isSome_lt h

/-- A strict word has no weight from the head index on, apart from the head. -/
lemma ConnectionWord.weight_eq_none_of_le {n m : Dim} {c : Fin n} {α : Fin 2}
    {rest : ConnectionWord n m}
    (hγ : KConnectionLettersCanonical (ConnectionWord.cons c α rest).letters) {i : ℕ}
    (hi : (c : ℕ) ≤ i) : rest.weight i = none :=
  Option.not_isSome_iff_eq_none.mp fun h => absurd (hγ.lt_of_lookup_isSome h) (by
    simp only
    omega)

/-- The first input of the block that feeds output `k`. -/
def ConnectionWord.blockStart : {p q : Dim} → ConnectionWord p q → Fin q → Fin p
  | _, _, .nil _ => id
  | _, _, .cons c _ rest => fun k =>
      if (rest.blockStart k : ℕ) ≤ c then (rest.blockStart k).castSucc
      else (rest.blockStart k).succ

lemma ConnectionWord.blockStart_strictMono {p q : Dim} (γ : ConnectionWord p q) :
    StrictMono γ.blockStart := by
  induction γ with
  | nil n => exact strictMono_id
  | @cons n m c α rest ih =>
      intro k k' hkk'
      have h := ih hkk'
      simp only [ConnectionWord.blockStart]
      rw [Fin.lt_def] at h
      split_ifs <;> simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ] <;> omega

/-- Below the head index, the first connection does not change a chain. -/
lemma chainVal_cons_of_le {n m : Dim} (c : Fin n) (α : Fin 2) (rest : ConnectionWord n m)
    (hnone : ∀ i, (c : ℕ) ≤ i → rest.weight i = none) (x : Cube (n + 1)) (s : Fin n)
    (hs : (s : ℕ) ≤ c) :
    chainVal rest.weight (γ[c, α] x) s =
      chainVal (ConnectionWord.cons c α rest).weight x s.castSucc := by
  have hwc : (ConnectionWord.cons c α rest).weight c = some α := by
    simp [ConnectionWord.weight_cons]
  rcases eq_or_lt_of_le hs with hsc | hsc
  · -- At the head index, the chain of `rest` reads the merged coordinate.
    obtain rfl : s = c := Fin.ext hsc
    have hc1 : (s : ℕ) + 1 < n + 1 := by omega
    have hnext : (ConnectionWord.cons s α rest).weight ((s : ℕ) + 1) = none := by
      rw [ConnectionWord.weight_cons, ite_eq_right (by omega), hnone _ (by omega)]
    rw [chainVal_of_none _ (hnone s le_rfl), connection_apply_self,
      chainVal_of_some _ (j := s.castSucc) hwc hc1, chainVal_of_none _ hnext]
    rfl
  · have hne : (s : ℕ) ≠ c := hsc.ne
    have hys : γ[c, α] x s = x s.castSucc := by
      rw [connection_apply_of_ne _ _ _ _ _ (Fin.ne_of_val_ne hne),
        Fin.succAbove_of_castSucc_lt _ _ (by simp [Fin.lt_def]; omega)]
    have hw : (ConnectionWord.cons c α rest).weight s = rest.weight s := by
      rw [ConnectionWord.weight_cons, ite_eq_right hne]
    rcases hws : rest.weight s with _ | β
    · rw [chainVal_of_none _ hws, chainVal_of_none _ (j := s.castSucc) (hw.trans hws), hys]
    · have hs1 : (s : ℕ) + 1 < n := by omega
      rw [chainVal_of_some _ hws hs1,
        chainVal_of_some _ (j := s.castSucc) (hw.trans hws) (by simp), hys,
        chainVal_cons_of_le c α rest hnone x ⟨s + 1, hs1⟩ (by simp only; omega)]
      rfl
termination_by (c : ℕ) - s

/-- Above the head index, a chain of `rest` is a single shifted coordinate. -/
lemma chainVal_cons_of_lt {n m : Dim} (c : Fin n) (α : Fin 2) (rest : ConnectionWord n m)
    (hnone : ∀ i, (c : ℕ) ≤ i → rest.weight i = none) (x : Cube (n + 1)) (s : Fin n)
    (hs : (c : ℕ) < s) :
    chainVal rest.weight (γ[c, α] x) s =
      chainVal (ConnectionWord.cons c α rest).weight x s.succ := by
  have hw : (ConnectionWord.cons c α rest).weight ((s : ℕ) + 1) = none := by
    rw [ConnectionWord.weight_cons, ite_eq_right (by omega), hnone _ (by omega)]
  rw [chainVal_of_none _ (hnone s hs.le), chainVal_of_none _ (j := s.succ) hw,
    connection_apply_of_ne _ _ _ _ _ (Fin.ne_of_val_ne (by omega)),
    Fin.succAbove_of_le_castSucc _ _ (by simp [Fin.le_def]; omega)]

section Strict

variable {p q : Dim} (γ : ConnectionWord p q) (hγ : KConnectionLettersCanonical γ.letters)
include hγ

lemma ConnectionWord.isBlockStart_blockStart (k : Fin q) :
    IsBlockStart γ.weight (γ.blockStart k) := by
  induction γ with
  | nil n => exact Or.inr rfl
  | @cons n m c α rest ih =>
      have hnone := fun i (hi : (c : ℕ) ≤ i) => ConnectionWord.weight_eq_none_of_le hγ hi
      have hr := ih hγ.tail k
      simp only [ConnectionWord.blockStart]
      split_ifs with hs
      · rw [IsBlockStart, Fin.val_castSucc]
        by_cases h0 : (rest.blockStart k : ℕ) = 0
        · exact Or.inl h0
        · refine Or.inr ?_
          rw [ConnectionWord.weight_cons, ite_eq_right (by omega)]
          exact hr.resolve_left h0
      · refine Or.inr ?_
        rw [Fin.val_succ, Nat.add_sub_cancel, ConnectionWord.weight_cons, ite_eq_right (by omega),
          hnone _ (by omega)]

lemma ConnectionWord.exists_blockStart_eq (j : Fin p) (hj : IsBlockStart γ.weight j) :
    ∃ k, γ.blockStart k = j := by
  induction γ with
  | nil n => exact ⟨j, rfl⟩
  | @cons n m c α rest ih =>
      have hnone := fun i (hi : (c : ℕ) ≤ i) => ConnectionWord.weight_eq_none_of_le hγ hi
      simp only [ConnectionWord.blockStart]
      by_cases hjc : (j : ℕ) ≤ c
      · -- A start at or below the head index is a start of `rest`.
        have hj' : IsBlockStart rest.weight (j : ℕ) := by
          by_cases h0 : (j : ℕ) = 0
          · exact Or.inl h0
          · have h := hj.resolve_left h0
            rw [ConnectionWord.weight_cons, ite_eq_right (by omega)] at h
            exact Or.inr h
        obtain ⟨k, hk⟩ := ih hγ.tail ⟨j, by omega⟩ hj'
        refine ⟨k, ?_⟩
        rw [ite_eq_left (by rw [hk]; exact hjc)]
        ext
        simp [hk]
      · -- A start above the head index is one past a start of `rest`.
        have hj2 : (c : ℕ) + 1 < j := by
          by_contra hcon
          have h := hj.resolve_left (by omega)
          rw [ConnectionWord.weight_cons, ite_eq_left (by omega)] at h
          exact Option.some_ne_none _ h
        have hstart : IsBlockStart rest.weight ((j : ℕ) - 1) :=
          Or.inr (hnone _ (by omega))
        obtain ⟨k, hk⟩ := ih hγ.tail ⟨(j : ℕ) - 1, by omega⟩ hstart
        refine ⟨k, ?_⟩
        rw [ite_eq_right (by rw [hk]; simp only; omega)]
        ext
        simp only [hk, Fin.val_succ]
        omega

/-- The closed form: output `k` of a strict word is the chain over its block. -/
theorem ConnectionWord.toOrderHom_apply_eq_chainVal (x : Cube p) (k : Fin q) :
    γ.toOrderHom x k = chainVal γ.weight x (γ.blockStart k) := by
  induction γ with
  | nil n => exact (chainVal_of_none x rfl).symm
  | @cons n m c α rest ih =>
      have hnone := fun i (hi : (c : ℕ) ≤ i) => ConnectionWord.weight_eq_none_of_le hγ hi
      change rest.toOrderHom (γ[c, α] x) k = _
      rw [ih hγ.tail]
      simp only [ConnectionWord.blockStart]
      split_ifs with hs
      · exact chainVal_cons_of_le c α rest hnone x _ hs
      · exact chainVal_cons_of_lt c α rest hnone x _ (by omega)

lemma ConnectionWord.exists_inBlock (a : Fin p) :
    ∃ k, InBlock γ.weight (γ.blockStart k) a := by
  obtain ⟨a, ha⟩ := a
  induction a with
  | zero =>
      obtain ⟨k, hk⟩ := γ.exists_blockStart_eq hγ ⟨0, ha⟩ (Or.inl rfl)
      exact ⟨k, by rw [hk]; exact ⟨le_rfl, fun m h1 h2 => absurd h2 (by omega)⟩⟩
  | succ a ih =>
      rcases hwa : γ.weight a with _ | β
      · -- The previous position ends a block, so `a + 1` starts one.
        obtain ⟨k, hk⟩ := γ.exists_blockStart_eq hγ ⟨a + 1, ha⟩ (Or.inr (by simpa using hwa))
        exact ⟨k, by rw [hk]; exact ⟨le_rfl, fun m h1 h2 => absurd h2 (by simp at h1 ⊢; omega)⟩⟩
      · -- The previous position has a weight, so `a + 1` is in the same block.
        obtain ⟨k, hk1, hk2⟩ := ih (by omega)
        refine ⟨k, by simp only at hk1 ⊢; omega, fun m h1 h2 => ?_⟩
        rcases (show m = a ∨ m < a by simp only at h2; omega) with rfl | hm
        · simp [hwa]
        · exact hk2 m h1 hm

lemma ConnectionWord.dependsAt_iff (k : Fin q) (a : Fin p) :
    DependsAt γ.toOrderHom k a ↔ InBlock γ.weight (γ.blockStart k) a := by
  have hw := γ.weight_valid
  constructor
  · -- Outside its block, the chain of output `k` does not read `a`.
    rintro ⟨x, y, hxy, hne⟩
    by_contra hna
    apply hne
    rw [γ.toOrderHom_apply_eq_chainVal hγ, γ.toOrderHom_apply_eq_chainVal hγ]
    exact chainVal_congr hw _ fun b hb => hxy b (by rintro rfl; exact hna hb)
  · -- Witness: units before `a`, and the rest of the chain at the unit of `a`.
    intro ha
    let z : Cube p := fun m =>
      if (γ.blockStart k : ℕ) ≤ m ∧ (m : ℕ) < a then (γ.weight m).getD 0 else 0
    obtain ⟨x, hxz, hnext⟩ : ∃ x : Cube p, (∀ m : Fin p, (m : ℕ) < (a : ℕ) + 1 → x m = z m) ∧
        ∀ ω (h : (a : ℕ) + 1 < p), γ.weight a = some ω → chainVal γ.weight x ⟨a + 1, h⟩ = ω := by
      rcases hwa : γ.weight a with _ | ω
      · exact ⟨z, fun _ _ => rfl, fun ω _ h => by simp at h⟩
      · have ha1 : (a : ℕ) + 1 < p := hw _ (by simp [hwa])
        obtain ⟨x, hx, hval⟩ := chainVal_surj hw z ⟨a + 1, ha1⟩ ω
        refine ⟨x, hx, fun ω' h h' => ?_⟩
        obtain rfl : ω = ω' := Option.some_inj.mp h'
        exact hval
    have hpre : ∀ m : Fin p, (γ.blockStart k : ℕ) ≤ m → (m : ℕ) < a →
        γ.weight m = some (x m) := by
      intro m h1 h2
      rw [hxz m (by omega)]
      simp only [z, h1, h2, and_self, ite_true]
      exact eq_some_getD (ha.2 m h1 h2)
    have hval := chainVal_update_eq hw _ a ha x hpre hnext
    refine ⟨Function.update x a 0, Function.update x a 1, fun j hj => by
      rw [Function.update_of_ne hj, Function.update_of_ne hj], ?_⟩
    rw [γ.toOrderHom_apply_eq_chainVal hγ, γ.toOrderHom_apply_eq_chainVal hγ, hval, hval]
    decide

/-- An earlier input of a block kills every later input of the block. -/
lemma ConnectionWord.kills_of_lt (k : Fin q) {a b : Fin p}
    (hb : InBlock γ.weight (γ.blockStart k) b) (ha : InBlock γ.weight (γ.blockStart k) a)
    (hba : b < a) : Kills γ.toOrderHom b a := by
  have hw := γ.weight_valid
  have hba' : (b : ℕ) < a := hba
  obtain ⟨β, hβ⟩ := Option.isSome_iff_exists.mp (ha.2 b hb.1 hba')
  have hb1 : (b : ℕ) + 1 < p := hw _ (by simp [hβ])
  -- Fix `b` at the absorbing value `1 - β`.
  refine ⟨1 - β, fun x y hx hy hxy => ?_⟩
  funext k'
  rw [γ.toOrderHom_apply_eq_chainVal hγ, γ.toOrderHom_apply_eq_chainVal hγ]
  by_cases hak : InBlock γ.weight (γ.blockStart k') a
  · -- The block of `a` is the block of `b`: the chains agree before `b`, and are
    -- absorbed at `b`.
    have hk : γ.blockStart k' = γ.blockStart k := Fin.ext (inBlock_unique
      (γ.isBlockStart_blockStart hγ k') (γ.isBlockStart_blockStart hγ k) hak ha)
    rw [hk]
    refine chainVal_cut hw _ b hb (fun m h1 h2 => hxy m (by rintro rfl; omega)) ?_
    rw [chainVal_of_some x hβ hb1, chainVal_of_some y hβ hb1, hx, hy, connectionOp_absorb,
      connectionOp_absorb]
  · exact chainVal_congr hw _ fun c hc => hxy c (by rintro rfl; exact hak hc)

/-- An input kills only inputs of its own block. -/
lemma ConnectionWord.inBlock_of_kills {a b : Fin p} (h : Kills γ.toOrderHom a b) (k : Fin q)
    (hb : InBlock γ.weight (γ.blockStart k) b) : InBlock γ.weight (γ.blockStart k) a := by
  by_contra hna
  obtain ⟨v, hv⟩ := h
  obtain ⟨x, y, hxy, hne⟩ := (γ.dependsAt_iff hγ k b).mpr hb
  -- Fixing `a` does not change output `k`, which still depends on `b`.
  have hfix : ∀ z : Cube p, γ.toOrderHom (Function.update z a v) k = γ.toOrderHom z k := by
    intro z
    rw [γ.toOrderHom_apply_eq_chainVal hγ, γ.toOrderHom_apply_eq_chainVal hγ]
    exact chainVal_congr γ.weight_valid _ fun c hc =>
      Function.update_of_ne (by rintro rfl; exact hna hc) _ _
  apply hne
  rw [← hfix x, ← hfix y, hv _ _ (Function.update_self _ _ _) (Function.update_self _ _ _)]
  intro j hj
  by_cases hja : j = a
  · subst hja
    simp
  · rw [Function.update_of_ne hja, Function.update_of_ne hja]
    exact hxy j hj

/-- A later input does not kill an earlier input across a change of weight. -/
lemma ConnectionWord.not_kills_succ (i : ℕ) (h : i + 2 < p) {α β : Fin 2}
    (hα : γ.weight i = some α) (hβ : γ.weight (i + 1) = some β) (hαβ : α ≠ β) :
    ¬Kills γ.toOrderHom ⟨i + 1, by omega⟩ ⟨i, by omega⟩ := by
  have hw := γ.weight_valid
  rintro ⟨v, hv⟩
  have hi1 : i + 1 < p := by omega
  obtain ⟨k, hk⟩ := γ.exists_inBlock hγ ⟨i, by omega⟩
  -- Units before `i`, the value `v` at `i + 1`, and the chain after `i` at the unit `α`
  -- of `i`. Then the chain from the block start returns the value at `i`.
  let z : Cube p := fun m =>
    if (γ.blockStart k : ℕ) ≤ m ∧ (m : ℕ) < i then (γ.weight m).getD 0
    else if (m : ℕ) = i + 1 then v else 0
  have hzv : z ⟨i + 1, hi1⟩ = v := by simp [z]
  obtain ⟨x, hxz, hnext⟩ : ∃ x : Cube p, (∀ m : Fin p, (m : ℕ) < i + 2 → x m = z m) ∧
      chainVal γ.weight x ⟨i + 1, hi1⟩ = α := by
    by_cases hv' : v = 1 - β
    · -- `v` is absorbing for `β`, and `1 - β = α`.
      refine ⟨z, fun _ _ => rfl, ?_⟩
      rw [chainVal_of_some z hβ (by simp only; omega), hzv, hv', connectionOp_absorb,
        ← eq_one_sub_of_ne hαβ]
    · -- `v` is the unit `β`, so the rest of the chain must be `α`.
      obtain rfl := eq_of_ne_one_sub hv'
      obtain ⟨x, hx, hval⟩ := chainVal_surj hw z ⟨i + 2, h⟩ α
      refine ⟨x, hx, ?_⟩
      rw [chainVal_of_some x hβ (by simp only; omega), hx ⟨i + 1, hi1⟩ (by simp only; omega),
        hzv, connectionOp_left_unit]
      exact hval
  have hpre : ∀ m : Fin p, (γ.blockStart k : ℕ) ≤ m → (m : ℕ) < i →
      γ.weight m = some (x m) := by
    intro m h1 h2
    rw [hxz m (by omega)]
    simp only [z, h1, h2, and_self, ite_true]
    exact eq_some_getD (hk.2 m h1 h2)
  have hval := chainVal_update_eq hw _ ⟨i, by omega⟩ hk x hpre (fun ω h' hω => by
    obtain rfl : α = ω := Option.some_inj.mp (hα.symm.trans hω)
    exact hnext)
  have hxv : ∀ c : Fin 2, Function.update x ⟨i, by omega⟩ c ⟨i + 1, hi1⟩ = v := by
    intro c
    rw [Function.update_of_ne (by simp [Fin.ext_iff]), hxz _ (by simp only; omega), hzv]
  have hkill := congrFun (hv _ _ (hxv 0) (hxv 1) fun j hj => by
    rw [Function.update_of_ne hj, Function.update_of_ne hj]) k
  rw [γ.toOrderHom_apply_eq_chainVal hγ, γ.toOrderHom_apply_eq_chainVal hγ, hval, hval] at hkill
  exact absurd hkill (by decide)

theorem ConnectionWord.lt_of_precedes {a b : Fin p} (h : Precedes γ.toOrderHom a b) :
    a < b := by
  rw [Fin.lt_def]
  rcases h with ⟨k, k', hkk', hda, hdb⟩ | ⟨hab, hnba⟩
  · -- Different outputs: the block of `k` ends before the block of `k'` starts.
    have ha := (γ.dependsAt_iff hγ k a).mp hda
    have hb := (γ.dependsAt_iff hγ k' b).mp hdb
    have hlt : (γ.blockStart k : ℕ) < γ.blockStart k' := γ.blockStart_strictMono hkk'
    have hs := (γ.isBlockStart_blockStart hγ k').resolve_left (by omega)
    by_contra hba
    have hb1 := hb.1
    have hw := ha.2 ((γ.blockStart k' : ℕ) - 1) (by omega) (by omega)
    rw [hs] at hw
    simp at hw
  · -- Same block: a later input that kills an earlier one is killed by it.
    by_contra hba
    rcases eq_or_lt_of_le (not_lt.mp hba) with hab' | hba'
    · obtain rfl : b = a := Fin.ext hab'
      exact hnba hab
    · obtain ⟨k, hk⟩ := γ.exists_inBlock hγ b
      exact hnba (γ.kills_of_lt hγ k hk (γ.inBlock_of_kills hγ hab k hk) hba')

theorem ConnectionWord.precedes_of_not_isBlockSwap (i : ℕ) (h : i + 1 < p)
    (hi : ¬γ.IsBlockSwap i) : Precedes γ.toOrderHom ⟨i, by omega⟩ ⟨i + 1, h⟩ := by
  unfold ConnectionWord.IsBlockSwap at hi
  obtain ⟨k, hk⟩ := γ.exists_inBlock hγ ⟨i, by omega⟩
  rcases hwi : γ.weight i with _ | α
  · -- `i` ends a block, and `i + 1` starts the next one.
    left
    obtain ⟨k', hk'⟩ := γ.exists_blockStart_eq hγ ⟨i + 1, h⟩ (Or.inr (by simpa using hwi))
    refine ⟨k, k', ?_, (γ.dependsAt_iff hγ k _).mpr hk, (γ.dependsAt_iff hγ k' _).mpr ?_⟩
    · apply γ.blockStart_strictMono.lt_iff_lt.mp
      rw [hk', Fin.lt_def]
      have := hk.1
      simp only at this ⊢
      omega
    · rw [hk']
      exact ⟨le_rfl, fun m h1 h2 => absurd h2 (by omega)⟩
  · rcases hwi1 : γ.weight (i + 1) with _ | β
    · simp [hwi, hwi1] at hi
    · -- `i` and `i + 1` are indices of different weights in one block.
      have hβα : β ≠ α := by simpa [hwi, hwi1] using hi
      right
      have h2 : i + 2 < p := by
        have := γ.weight_isSome_lt (i := i + 1) (by simp [hwi1])
        omega
      have hk1 : InBlock γ.weight (γ.blockStart k) (i + 1) := by
        refine ⟨by have := hk.1; simp only at this; omega, fun m h1 h2 => ?_⟩
        rcases (show m = i ∨ m < i by omega) with rfl | hm
        · simp [hwi]
        · exact hk.2 m h1 hm
      exact ⟨γ.kills_of_lt hγ k hk hk1 (by simp [Fin.lt_def]),
        γ.not_kills_succ hγ i h2 hwi hwi1 hβα.symm⟩

end Strict

end Cubical

end AutoformalizationGuide.CaseStudy.CubicalSites
