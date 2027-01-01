module

public import SymPlGH.Paper.Section14RecordMoveM2Op

/-!
# A crossing written and removed at once leaves the readings as they were (proof of Lemma 14.8)

In the contraction the crossing `K₀` by the string of the moved interval is written with its two sides in the
readings (`m2Entry`); when the interval has no piece, or the tree of `x` is a leg that ends nowhere, the normal form
removes it again (`NormStep.stub`) before anything is placed for it. Since `K₀` is a fresh key, the removal takes
exactly the two sides that were written: the entry is the entry without them (`fuse_stub_m2Entry`). A removal
commutes with every step of the normal form that does not name its key (`fuse_stub_comm`, `fuseSteps_stub`), so it
may be made first (`fuseSteps_stub_split`). So no record of the moves carries the two sides of `K₀` without a content
for them.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open

/-- **The items of a dart after the contraction, without the crossing `K₀`**: at `L b` its items and the items of `rc`
after those of the stretch of `c`; at `ra` the items of the stretch of `a`, those of the moved interval, then the
rest. -/
def m2EntryBare (old : ℕ → List RItem) (Lb rc ra : ℕ) (na nc : ℕ) (moved : List RItem) (i : ℕ) : List RItem :=
  let base := if i = Lb then old Lb ++ (old rc).drop nc else old i
  if i = ra then base.take na ++ moved ++ base.drop na else base

/-- The test of a removal of the crossing `K₀`: an item that is a side of `K₀`. -/
def stubTest (K₀ : ℕ) (it : RItem) : Bool := decide (it.key = K₀) && it.side.isSome

theorem stub_fuse (K₀ p : ℕ) (inv : Bool) (l : List RItem) :
    (NormStep.stub K₀ p inv).fuse l = l.filter fun it => !stubTest K₀ it := rfl

theorem filter_stub_of_fresh {K₀ : ℕ} {l : List RItem} (h : ∀ it ∈ l, it.key ≠ K₀) :
    l.filter (fun it => !stubTest K₀ it) = l := by
  apply List.filter_eq_self.mpr
  intro it hit
  have hk : it.key ≠ K₀ := h it hit
  unfold stubTest
  simp only [hk, decide_false, Bool.false_and, Bool.not_false]

/-- **The removal of a fresh crossing `K₀` takes exactly its two written sides.** -/
theorem fuse_stub_m2Entry {old : ℕ → List RItem} {Lb rc ra na nc : ℕ} {moved : List RItem} {K₀ Y : ℕ} (p : ℕ)
    (inv : Bool) (hold : ∀ j, ∀ it ∈ old j, it.key ≠ K₀) (hmoved : ∀ it ∈ moved, it.key ≠ K₀) (i : ℕ)
    (hna : i = ra → i = Lb → na ≤ (old Lb).length) :
    (NormStep.stub K₀ p inv).fuse (m2Entry old Lb rc ra na nc moved K₀ Y i) = m2EntryBare old Lb rc ra na nc moved i := by
  have hK : stubTest K₀ ⟨K₀, some true, Y⟩ = true := by simp [stubTest]
  have hK' : stubTest K₀ ⟨K₀, some false, Y⟩ = true := by simp [stubTest]
  have fr : ∀ {l : List RItem}, (∀ it ∈ l, it.key ≠ K₀) → l.filter (fun it => !stubTest K₀ it) = l :=
    fun h => filter_stub_of_fresh h
  have frT : ∀ (j n : ℕ), ((old j).take n).filter (fun it => !stubTest K₀ it) = (old j).take n :=
    fun j n => fr fun it hit => hold j it (List.mem_of_mem_take hit)
  have frD : ∀ (j n : ℕ), ((old j).drop n).filter (fun it => !stubTest K₀ it) = (old j).drop n :=
    fun j n => fr fun it hit => hold j it (List.mem_of_mem_drop hit)
  have fx : ∀ (A C : List RItem) (x : RItem), stubTest K₀ x = true →
      (A ++ [x] ++ C).filter (fun it => !stubTest K₀ it) =
        A.filter (fun it => !stubTest K₀ it) ++ C.filter (fun it => !stubTest K₀ it) := by
    intro A C x hx
    simp [List.filter_append, hx]
  rw [stub_fuse]
  unfold m2Entry m2EntryBare
  by_cases hL : i = Lb
  · subst hL
    by_cases hR : i = ra
    · subst hR
      have hn := hna rfl rfl
      simp only [eq_self_iff_true, ite_true]
      rw [List.append_assoc (old i), List.take_append_of_le_length hn, List.drop_append_of_le_length hn,
        List.take_append_of_le_length hn, List.drop_append_of_le_length hn]
      simp [List.filter_append, hK, hK', frT, frD, fr hmoved]
    · simp only [eq_self_iff_true, ite_true, hR, ite_false]
      rw [fx _ _ _ hK, fr (hold i), frD]
  · by_cases hR : i = ra
    · subst hR
      simp only [eq_self_iff_true, ite_true, hL, ite_false]
      rw [fx _ _ _ hK']
      simp only [List.filter_append, frT, frD, fr hmoved]
    · simp only [hL, hR, ite_false]
      exact fr (hold i)

/-! ## A removal commutes with the steps that do not name its key -/

/-- **A step of the normal form that does not name the key `K₀`.** -/
def NormStep.Avoids (K₀ : ℕ) : NormStep → Prop
  | .merge key k₁ k₂ _ _ _ => key ≠ K₀ ∧ k₁ ≠ K₀ ∧ k₂ ≠ K₀
  | .absorb key kc kr _ _ _ => key ≠ K₀ ∧ kc ≠ K₀ ∧ kr ≠ K₀
  | .stub _ _ _ => True

/-- **A removal commutes with a step that does not name its key.** -/
theorem fuse_stub_comm {K₀ : ℕ} (p : ℕ) (inv : Bool) {x : NormStep} (hx : x.Avoids K₀) (l : List RItem) :
    x.fuse ((NormStep.stub K₀ p inv).fuse l) = (NormStep.stub K₀ p inv).fuse (x.fuse l) := by
  rw [stub_fuse, stub_fuse]
  cases x with
  | stub key p' inv' =>
    simp only [NormStep.fuse, List.filter_filter, Bool.and_comm]
  | merge key k₁ k₂ n₁ n₂ P =>
    obtain ⟨h₀, h₁, h₂⟩ := hx
    simp only [NormStep.fuse]
    induction l with
    | nil => rfl
    | cons it l ih =>
      simp only [List.filter_cons, List.filterMap_cons]
      by_cases hs : stubTest K₀ it = true
      · have hk : it.key = K₀ := by simp [stubTest] at hs; exact hs.1
        have e₁ : ¬ (it.key = k₁ ∧ it.side.isSome) := fun h => h₁ (h.1 ▸ hk)
        have e₂ : ¬ (it.key = k₂ ∧ it.side.isSome) := fun h => h₂ (h.1 ▸ hk)
        simp only [hs, Bool.not_true, Bool.false_eq_true, ite_false, e₁, e₂, ite_false, List.filter_cons]
        rw [ih]
      · have hs' : stubTest K₀ it = false := by simpa using hs
        simp only [hs', Bool.not_false, ite_true, List.filterMap_cons]
        split_ifs with e₁ e₂
        · have : stubTest K₀ ⟨key, it.side, P⟩ = false := by simp [stubTest, h₀]
          simp only [List.filter_cons, this, Bool.not_false, ite_true, ih]
        · exact ih
        · simp only [List.filter_cons, hs', Bool.not_false, ite_true, ih]
  | absorb key kc kr n m P =>
    obtain ⟨h₀, h₁, h₂⟩ := hx
    simp only [NormStep.fuse]
    induction l with
    | nil => rfl
    | cons it l ih =>
      simp only [List.filter_cons, List.filterMap_cons]
      by_cases hs : stubTest K₀ it = true
      · have hk : it.key = K₀ := by simp [stubTest] at hs; exact hs.1
        have e₁ : ¬ (it.key = kc ∧ it.side = some false) := fun h => h₁ (h.1 ▸ hk)
        have e₂ : ¬ ((it.key = kc ∧ it.side = some true) ∨ (it.key = kr ∧ it.side = none)) := by
          rintro (h | h)
          · exact h₁ (h.1 ▸ hk)
          · exact h₂ (h.1 ▸ hk)
        simp only [hs, Bool.not_true, Bool.false_eq_true, ite_false, e₁, e₂, List.filter_cons]
        rw [ih]
      · have hs' : stubTest K₀ it = false := by simpa using hs
        simp only [hs', Bool.not_false, ite_true, List.filterMap_cons]
        split_ifs with e₁ e₂
        · have : stubTest K₀ ⟨key, none, P⟩ = false := by simp [stubTest]
          simp only [List.filter_cons, this, Bool.not_false, ite_true, ih]
        · exact ih
        · simp only [List.filter_cons, hs', Bool.not_false, ite_true, ih]

/-- **A removal commutes with steps that do not name its key.** -/
theorem fuseSteps_stub {K₀ : ℕ} (p : ℕ) (inv : Bool) :
    ∀ (steps : List NormStep), (∀ x ∈ steps, x.Avoids K₀) → ∀ l : List RItem,
      fuseSteps steps ((NormStep.stub K₀ p inv).fuse l) = (NormStep.stub K₀ p inv).fuse (fuseSteps steps l)
  | [], _, _ => rfl
  | x :: steps, h, l => by
    simp only [fuseSteps, List.foldl_cons]
    have := fuseSteps_stub p inv steps (fun y hy => h y (List.mem_cons_of_mem _ hy)) (x.fuse l)
    unfold fuseSteps at this
    rw [fuse_stub_comm p inv (h x List.mem_cons_self), this]

/-- **A removal among the steps may be made first**, when the steps before it do not name its key. -/
theorem fuseSteps_stub_split {K₀ : ℕ} (p : ℕ) (inv : Bool) (steps₁ steps₂ : List NormStep)
    (h : ∀ x ∈ steps₁, x.Avoids K₀) (l : List RItem) :
    fuseSteps (steps₁ ++ NormStep.stub K₀ p inv :: steps₂) l =
      fuseSteps (steps₁ ++ steps₂) ((NormStep.stub K₀ p inv).fuse l) := by
  have e : ∀ (s t : List NormStep) (l : List RItem), fuseSteps (s ++ t) l = fuseSteps t (fuseSteps s l) := by
    intro s t l; simp [fuseSteps, List.foldl_append]
  rw [e, e, fuseSteps_stub p inv steps₁ h l]
  rfl

end SymPlGH.Paper.Section14Record
