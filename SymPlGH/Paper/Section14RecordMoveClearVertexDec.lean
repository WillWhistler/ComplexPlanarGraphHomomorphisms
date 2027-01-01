module

public import SymPlGH.Paper.Section14RecordMoveClearVertexSectors
public import SymPlGH.Paper.Section14RecordMoveClearVertexGaps
public import SymPlGH.Paper.Section14RecordMoveWBStagesCups

/-!
# The cups of a sector of a cleared tree (proof of Theorem 14.10, `Clearing`)

A sector of the contour of the cleared tree (the tokens between two corner leaves) is cut by its gaps into runs
(`Dec`): each run spells, after the second side of the cup before it, a middle part and then the first side of the cup
after it. The middle parts make the old contents of the corner; the contour of the sector is the old contents with
the blocks of the cups inserted, both as names (`Dec.inserts`, at the letters where the record places them,
`secCups`) and as items (`Dec.cupsIn`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack

/-! ## Blocks inserted into a list of names -/

/-- **Blocks inserted one after the other**, each at a letter of the list built so far, of twice the length of the
string of its node. -/
inductive Inserts (ws : WordProgram) : List ℕ → List ((ℕ × ℕ) × List ℕ) → List ℕ → Prop
  | nil (N : List ℕ) : Inserts ws N [] N
  | cons (N₀ : List ℕ) (p P : ℕ) (B : List ℕ) (C : List ((ℕ × ℕ) × List ℕ)) (N : List ℕ) :
      B.length = 2 * (ws.word P).length → p ≤ N₀.length → Inserts ws (N₀.take p ++ B ++ N₀.drop p) C N →
      Inserts ws N₀ (((p, P), B) :: C) N

/-- The cups placed one after the other on a value. -/
def insCups (ws : WordProgram) : List (ℕ × ℕ) → NVal → NVal
  | [], v => v
  | c :: C, v => insCups ws C (NVal.insertOut c.1 (NVal.cupOf (ws.word c.2)) v)

theorem slice_mid {α : Type} (L₁ B L₂ : List α) : ((L₁ ++ B ++ L₂).drop L₁.length).take B.length = B := by
  rw [List.append_assoc, List.drop_left, List.take_left]

theorem remove_mid {α : Type} (L₁ B L₂ : List α) :
    (L₁ ++ B ++ L₂).take L₁.length ++ (L₁ ++ B ++ L₂).drop (L₁.length + B.length) = L₁ ++ L₂ := by
  rw [List.append_assoc, List.take_left, ← List.length_append, ← List.append_assoc, List.drop_left]

/-- **The value with placed cups, read through names**: the cups of the inserted blocks times the old value on the
old names. -/
theorem insCups_value (ws : WordProgram) (ℓ : ℕ → ℕ) : ∀ {N₀ : List ℕ} {C : List ((ℕ × ℕ) × List ℕ)} {N : List ℕ},
    Inserts ws N₀ C N → ∀ v : NVal,
      (insCups ws (C.map Prod.fst) v).f (N.map ℓ) [] =
        (C.map fun c => cupLen (ws.word c.1.2).length (c.2.map ℓ)).prod * v.f (N₀.map ℓ) []
  | _, _, _, .nil N, v => by simp [insCups]
  | _, _, _, .cons N₀ p P B C N hB hp h, v => by
    simp only [List.map_cons, insCups, List.prod_cons]
    rw [insCups_value ws ℓ h, insertOut_cupOf_f]
    have hpl : ((N₀.take p).map ℓ).length = p := by simp; omega
    have hBl : (B.map ℓ).length = 2 * (ws.word P).length := by simp [hB]
    have e₀ : (N₀.take p ++ B ++ N₀.drop p).map ℓ = (N₀.take p).map ℓ ++ B.map ℓ ++ (N₀.drop p).map ℓ := by
      simp [List.map_append]
    have e₁ : (((N₀.take p ++ B ++ N₀.drop p).map ℓ).drop p).take (2 * (ws.word P).length) = B.map ℓ := by
      rw [e₀]
      have := slice_mid ((N₀.take p).map ℓ) (B.map ℓ) ((N₀.drop p).map ℓ)
      rwa [hpl, hBl] at this
    have e₂ : ((N₀.take p ++ B ++ N₀.drop p).map ℓ).take p ++
        ((N₀.take p ++ B ++ N₀.drop p).map ℓ).drop (p + 2 * (ws.word P).length) = N₀.map ℓ := by
      rw [e₀]
      have := remove_mid ((N₀.take p).map ℓ) (B.map ℓ) ((N₀.drop p).map ℓ)
      rw [hpl, hBl] at this
      rw [this, ← List.map_append, List.take_append_drop]
    rw [e₁, e₂]
    ring


/-! ## Runs of a sector -/

/-- A token that is not a gap. -/
def CTok.notGap : CTok → Bool
  | .gap _ => false
  | _ => true

/-- An item of the contour is a leg. -/
def IsLeg (x : Decision.Even.Open.Item) : Prop := ∃ n, x = Sum.inl n

/-- **The runs of a contour between its gaps**: after the second side of the cup before it (reversed, `pre`), each run
spells a middle part and the first side of the cup after it; the cup at a gap has the length of the string of the
node of the gap. -/
inductive Dec (ws : WordProgram) (g : Naming) : List Decision.Even.Open.Item → List CTok →
    List (List Decision.Even.Open.Item) → List (Option ℕ × List ℕ × List ℕ) → Prop
  | last (pre A : List Decision.Even.Open.Item) (t : List CTok) :
      t.flatMap (tokLegs ws g) = pre ++ A → (∀ x ∈ t, x.notGap = true) → Dec ws g pre t [A] []
  | gap (pre A : List Decision.Even.Open.Item) (yf ys : List ℕ) (t : List CTok) (o : Option ℕ) (rest : List CTok)
      (As : List (List Decision.Even.Open.Item)) (cs : List (Option ℕ × List ℕ × List ℕ)) :
      t.flatMap (tokLegs ws g) = pre ++ A ++ yf.map Sum.inl → (∀ x ∈ t, x.notGap = true) →
      (gapWord ws o).length = yf.length → ys.length = yf.length →
      Dec ws g (ys.reverse.map Sum.inl) rest As cs →
      Dec ws g pre (t ++ CTok.gap o :: rest) (A :: As) ((o, yf, ys) :: cs)

/-- The blocks of the cups at the gaps with a node. -/
def blocksOf (cs : List (Option ℕ × List ℕ × List ℕ)) : List (List ℕ) :=
  cs.filterMap fun x => x.1.map fun _ => x.2.1 ++ x.2.2.reverse

theorem itemLegs_map_inl (L : List ℕ) : itemLegs (L.map Sum.inl) = L := by
  unfold itemLegs
  induction L with
  | nil => rfl
  | cons a L ih => simp only [List.map_cons, List.filterMap_cons, Sum.getLeft?_inl, ih]

theorem itemLegs_nil' : itemLegs ([] : List Decision.Even.Open.Item) = [] := rfl

theorem blocksOf_none (yf ys : List ℕ) (cs : List (Option ℕ × List ℕ × List ℕ)) :
    blocksOf ((none, yf, ys) :: cs) = blocksOf cs := rfl

theorem blocksOf_some (P : ℕ) (yf ys : List ℕ) (cs : List (Option ℕ × List ℕ × List ℕ)) :
    blocksOf ((some P, yf, ys) :: cs) = (yf ++ ys.reverse) :: blocksOf cs := rfl

theorem tokLegs_length (ws : WordProgram) (g : Naming) (t : CTok) :
    (itemLegs (tokLegs ws g t)).length = match t with
      | .item it => (ws.word it.node).length
      | _ => 0 := by
  cases t with
  | item it => simp only [tokLegs, RItem.legs, itemLegs_map_inl, length_names]
  | corner c => simp [tokLegs, itemLegs]
  | gap o => simp [tokLegs, itemLegs]

theorem secCups_noGap (ws : WordProgram) (g : Naming) : ∀ (t X : List CTok) (n : ℕ), (∀ x ∈ t, x.notGap = true) →
    secCups ws (t ++ X) n = secCups ws X (n + (itemLegs (t.flatMap (tokLegs ws g))).length)
  | [], X, n, _ => by simp [itemLegs]
  | x :: t, X, n, h => by
    have ih := secCups_noGap ws g t X
    have hx := h x List.mem_cons_self
    have ht : ∀ y ∈ t, y.notGap = true := fun y hy => h y (List.mem_cons_of_mem _ hy)
    cases x with
    | item it =>
      simp only [List.cons_append, secCups, List.flatMap_cons]
      rw [ih _ ht, itemLegs_append]
      have := tokLegs_length ws g (.item it)
      simp only at this
      rw [List.length_append, this]
      congr 1
      omega
    | corner c =>
      simp only [List.cons_append, secCups, List.flatMap_cons]
      rw [ih _ ht, itemLegs_append]
      simp only [tokLegs, itemLegs, List.filterMap_cons, Sum.getLeft?_inr, List.filterMap_nil, List.nil_append]
    | gap o => simp [CTok.notGap] at hx


theorem Dec.prefix {ws : WordProgram} {g : Naming} : ∀ {pre : List Decision.Even.Open.Item} {s : List CTok}
    {As : List (List Decision.Even.Open.Item)} {cs : List (Option ℕ × List ℕ × List ℕ)}, Dec ws g pre s As cs →
    ∃ R, s.flatMap (tokLegs ws g) = pre ++ R
  | _, _, _, _, .last pre A t ht _ => ⟨A, ht⟩
  | _, _, _, _, .gap pre A yf ys t o rest As cs ht _ _ _ _ =>
    ⟨A ++ yf.map Sum.inl ++ (CTok.gap o :: rest).flatMap (tokLegs ws g), by
      rw [List.flatMap_append, ht]; simp [List.append_assoc]⟩

/-- **The blocks inserted at the letters of the record**: the legs of a sector are the old legs (the middle parts)
with the blocks of its cups inserted where the record places them. -/
theorem Dec.inserts (ws : WordProgram) (g : Naming) : ∀ {pre : List Decision.Even.Open.Item} {s : List CTok}
    {As : List (List Decision.Even.Open.Item)} {cs : List (Option ℕ × List ℕ × List ℕ)}, Dec ws g pre s As cs →
    ∀ (R : List Decision.Even.Open.Item), s.flatMap (tokLegs ws g) = pre ++ R → ∀ (Lp : List ℕ) (n : ℕ),
      n + (itemLegs pre).length = Lp.length →
      Inserts ws (Lp ++ itemLegs As.flatten) ((secCups ws s n).zip (blocksOf cs)) (Lp ++ itemLegs R)
  | _, _, _, _, .last pre A t ht hng, R, hR, Lp, n, _ => by
    have hs : secCups ws t n = [] := by
      have := secCups_noGap ws g t [] n hng
      simpa [secCups] using this
    rw [ht] at hR
    have hRA : R = A := List.append_cancel_left hR.symm
    subst hRA
    simp only [hs, List.zip_nil_left, List.flatten_cons, List.flatten_nil, List.append_nil]
    exact Inserts.nil _
  | _, _, _, _, .gap pre A yf ys t o rest As cs ht hng hw hys hd, R, hR, Lp, n, hn => by
    rw [secCups_noGap ws g t _ n hng]
    obtain ⟨R', hR'⟩ := hd.prefix
    have hRe : R = A ++ yf.map Sum.inl ++ (ys.reverse.map Sum.inl ++ R') := by
      simp only [List.flatMap_append, List.flatMap_cons, tokLegs, List.nil_append, ht, hR'] at hR
      have := List.append_cancel_left (as := pre) (by simpa [List.append_assoc] using hR.symm)
      simpa [List.append_assoc] using this
    have hlt : (itemLegs (t.flatMap (tokLegs ws g))).length =
        (itemLegs pre).length + (itemLegs A).length + yf.length := by
      rw [ht, itemLegs_append, itemLegs_append, itemLegs_map_inl]; simp; omega
    rw [hlt, hRe]
    simp only [itemLegs_append, itemLegs_map_inl, List.flatten_cons]
    have hm : n + ((itemLegs pre).length + (itemLegs A).length + yf.length) =
        (Lp ++ itemLegs A).length + yf.length := by simp; omega
    rw [hm]
    cases o with
    | none =>
      have hyf : yf = [] := List.length_eq_zero_iff.mp (by simpa [gapWord] using hw.symm)
      have hys' : ys = [] := List.length_eq_zero_iff.mp (by rw [hys, hyf]; rfl)
      subst hyf hys'
      simp only [List.map_nil, List.reverse_nil, List.nil_append] at hR'
      simp only [secCups, blocksOf_none, List.reverse_nil, List.nil_append, List.append_nil, List.length_nil,
        Nat.add_zero]
      have ih := Dec.inserts ws g hd R' hR' (Lp ++ itemLegs A) (Lp ++ itemLegs A).length
        (by simp only [List.map_nil, List.reverse_nil, itemLegs_nil', List.length_nil, Nat.add_zero])
      simpa only [List.append_assoc] using ih
    | some P =>
      simp only [secCups, blocksOf_some, List.zip_cons_cons]
      have hwP : (ws.word P).length = yf.length := hw
      rw [show (Lp ++ itemLegs A).length + yf.length - (ws.word P).length = (Lp ++ itemLegs A).length by omega]
      refine Inserts.cons _ _ P (yf ++ ys.reverse) _ _ (by simp [hys, hwP]; omega) (by simp) ?_
      have e₁ : (Lp ++ (itemLegs A ++ itemLegs As.flatten)).take (Lp ++ itemLegs A).length ++ (yf ++ ys.reverse) ++
          (Lp ++ (itemLegs A ++ itemLegs As.flatten)).drop (Lp ++ itemLegs A).length =
          (Lp ++ itemLegs A ++ (yf ++ ys.reverse)) ++ itemLegs As.flatten := by
        rw [show Lp ++ (itemLegs A ++ itemLegs As.flatten) = (Lp ++ itemLegs A) ++ itemLegs As.flatten by simp,
          List.take_left, List.drop_left]
      rw [e₁]
      have ih := Dec.inserts ws g hd R' hR' (Lp ++ itemLegs A ++ (yf ++ ys.reverse))
        ((Lp ++ itemLegs A).length + yf.length)
        (by rw [itemLegs_map_inl]; simp [hys]; omega)
      simpa only [List.append_assoc] using ih

/-- **The contour of a sector is its old contour with the cups inserted**, as items. -/
theorem Dec.cupsIn {ws : WordProgram} {g : Naming} : ∀ {pre : List Decision.Even.Open.Item} {s : List CTok}
    {As : List (List Decision.Even.Open.Item)} {cs : List (Option ℕ × List ℕ × List ℕ)}, Dec ws g pre s As cs →
    ∀ (R : List Decision.Even.Open.Item), s.flatMap (tokLegs ws g) = pre ++ R →
      CupsIn As.flatten R (cs.map fun x => (x.2.1, x.2.2))
  | _, _, _, _, .last pre A t ht _, R, hR => by
    rw [ht] at hR
    rw [List.append_cancel_left hR.symm]
    simpa using CupsIn.refl A
  | _, _, _, _, .gap pre A yf ys t o rest As cs ht _ _ _ hd, R, hR => by
    obtain ⟨R', hR'⟩ := hd.prefix
    have hRe : R = A ++ yf.map Sum.inl ++ (ys.reverse.map Sum.inl ++ R') := by
      simp only [List.flatMap_append, List.flatMap_cons, tokLegs, List.nil_append, ht, hR'] at hR
      have := List.append_cancel_left (as := pre) (by simpa [List.append_assoc] using hR.symm)
      simpa [List.append_assoc] using this
    have ih := Dec.cupsIn hd R' hR'
    rw [hRe]
    have := (CupsIn.refl A).append (CupsIn.cup yf ys ih)
    simpa [List.map_append, List.append_assoc] using this

/-! ## Cutting a sector at a corner -/

theorem split_at_inr {L₁ L₂ P A Y : List Decision.Even.Open.Item} {k : ℕ}
    (h : L₁ ++ Sum.inr k :: L₂ = P ++ A ++ Y) (hP : ∀ x ∈ P, IsLeg x) (hY : ∀ x ∈ Y, IsLeg x) :
    ∃ A₁ A₂, A = A₁ ++ Sum.inr k :: A₂ ∧ L₁ = P ++ A₁ ∧ L₂ = A₂ ++ Y := by
  have notLeg : ¬ IsLeg (Sum.inr k : Decision.Even.Open.Item) := fun ⟨n, hn⟩ => by cases hn
  rw [List.append_assoc] at h
  rcases List.append_eq_append_iff.mp h with ⟨a₁, h₂, h₃⟩ | ⟨c₁, h₂, h₃⟩
  · cases a₁ with
    | nil =>
      simp only [List.append_nil, List.nil_append] at h₂ h₃
      cases A with
      | nil =>
        simp only [List.nil_append] at h₃
        exact absurd (hY _ (h₃ ▸ List.mem_cons_self)) notLeg
      | cons a₀ A₃ =>
        simp only [List.cons_append, List.cons.injEq] at h₃
        exact ⟨[], A₃, by rw [← h₃.1]; rfl, by simp [h₂], h₃.2⟩
    | cons a₀ a₂ =>
      simp only [List.cons_append, List.cons.injEq] at h₃
      exact absurd (hP _ (h₂ ▸ List.mem_append_right _ (h₃.1 ▸ List.mem_cons_self))) notLeg
  · rcases List.append_eq_append_iff.mp h₃ with ⟨a₂, h₄, h₅⟩ | ⟨c₂, h₄, h₅⟩
    · exact absurd (hY _ (h₅ ▸ List.mem_append_right _ List.mem_cons_self)) notLeg
    · cases c₂ with
      | nil =>
        simp only [List.nil_append] at h₅
        exact absurd (hY _ (h₅ ▸ List.mem_cons_self)) notLeg
      | cons c₀ c₃ =>
        simp only [List.cons_append, List.cons.injEq] at h₅
        exact ⟨c₁, c₃, by rw [h₄, ← h₅.1], h₂, h₅.2⟩

/-- A token that is not a corner leaf. -/
def CTok.notCorner : CTok → Bool
  | .corner _ => false
  | _ => true

theorem tokLegs_legs (ws : WordProgram) (g : Naming) : ∀ (s : List CTok), (∀ x ∈ s, x.notCorner = true) →
    ∀ y ∈ s.flatMap (tokLegs ws g), IsLeg y := by
  intro s hs y hy
  obtain ⟨t, ht, hyt⟩ := List.mem_flatMap.mp hy
  have := hs t ht
  cases t with
  | item it =>
    simp only [tokLegs, List.mem_map] at hyt
    obtain ⟨n, -, rfl⟩ := hyt
    exact ⟨n, rfl⟩
  | corner c => simp [CTok.notCorner] at this
  | gap o => simp [tokLegs] at hyt

theorem map_inl_legs (L : List ℕ) : ∀ y ∈ L.map (Sum.inl : ℕ → Decision.Even.Open.Item), IsLeg y := by
  intro y hy
  obtain ⟨n, -, rfl⟩ := List.mem_map.mp hy
  exact ⟨n, rfl⟩

/-- **A run decomposition cut at its first corner leaf**: the part before it and the part after it, the old contour
cut at the corner. -/
theorem Dec.split {ws : WordProgram} {g : Naming} : ∀ {pre : List Decision.Even.Open.Item} {s : List CTok}
    {As : List (List Decision.Even.Open.Item)} {cs : List (Option ℕ × List ℕ × List ℕ)}, Dec ws g pre s As cs →
    (∀ x ∈ pre, IsLeg x) → ∀ (s₁ : List CTok) (k : ℕ) (X : List CTok), s = s₁ ++ CTok.corner k :: X →
    (∀ x ∈ s₁, x.notCorner = true) →
    ∃ As₁ cs₁ As₂ cs₂, Dec ws g pre s₁ As₁ cs₁ ∧ Dec ws g [] X As₂ cs₂ ∧
      As.flatten = As₁.flatten ++ Sum.inr k :: As₂.flatten ∧ cs = cs₁ ++ cs₂
  | _, _, _, _, .last pre A t ht hng, hpre, s₁, k, X, hs, hs₁ => by
    subst hs
    rw [List.flatMap_append, List.flatMap_cons] at ht
    simp only [tokLegs, List.singleton_append] at ht
    obtain ⟨A₁, A₂, hA, h₁, h₂⟩ := split_at_inr (Y := []) (by simpa using ht) hpre (by simp)
    refine ⟨[A₁], [], [A₂], [], .last pre A₁ s₁ h₁ fun x hx => hng x (List.mem_append_left _ hx),
      .last [] A₂ X (by simpa using h₂) fun x hx => hng x (List.mem_append_right _ (List.mem_cons_of_mem _ hx)),
      by simp [hA], rfl⟩
  | _, _, _, _, .gap pre A yf ys t o rest As cs ht hng hw hys hd, hpre, s₁, k, X, hs, hs₁ => by
    rcases List.append_eq_append_iff.mp hs with ⟨a', h₂, h₃⟩ | ⟨c', h₂, h₃⟩
    · cases a' with
      | nil => simp at h₃
      | cons a₀ a₂ =>
        simp only [List.cons_append, List.cons.injEq] at h₃
        obtain ⟨rfl, h₃⟩ := h₃
        have ha₂ : ∀ x ∈ a₂, x.notCorner = true := fun x hx =>
          hs₁ x (by rw [h₂]; exact List.mem_append_right _ (List.mem_cons_of_mem _ hx))
        obtain ⟨As₁, cs₁, As₂, cs₂, d₁, d₂, e₁, e₂⟩ :=
          Dec.split hd (map_inl_legs _) a₂ k X h₃ ha₂
        refine ⟨A :: As₁, (o, yf, ys) :: cs₁, As₂, cs₂, ?_, d₂, by simp [e₁], by simp [e₂]⟩
        rw [h₂]
        exact .gap pre A yf ys t o a₂ As₁ cs₁ ht hng hw hys d₁
    · cases c' with
      | nil =>
        simp only [List.nil_append, List.cons.injEq] at h₃
        exact absurd h₃.1 (by simp)
      | cons c₀ c₂ =>
        simp only [List.cons_append, List.cons.injEq] at h₃
        obtain ⟨rfl, h₃⟩ := h₃
        have ht' := ht
        rw [h₂, List.flatMap_append, List.flatMap_cons] at ht'
        simp only [tokLegs, List.singleton_append] at ht'
        obtain ⟨A₁, A₂, hA, h₁, h₄⟩ := split_at_inr ht' hpre (map_inl_legs _)
        refine ⟨[A₁], [], A₂ :: As, (o, yf, ys) :: cs,
          .last pre A₁ s₁ h₁ fun x hx => hng x (by rw [h₂]; exact List.mem_append_left _ hx), ?_,
          by simp [hA], rfl⟩
        rw [h₃]
        exact .gap [] A₂ yf ys c₂ o rest As cs (by simpa using h₄)
          (fun x hx => hng x (by rw [h₂]; exact List.mem_append_right _ (List.mem_cons_of_mem _ hx))) hw hys hd

theorem splitCorners_free' : ∀ X : List CTok, (∀ t ∈ X, t.notCorner = true) → splitCorners X = [X]
  | [], _ => rfl
  | t :: X, h => by
    have ih := splitCorners_free' X fun u hu => h u (List.mem_cons_of_mem _ hu)
    cases t with
    | corner c => simp [CTok.notCorner] at h
    | item it => simp only [splitCorners, ih]
    | gap p => simp only [splitCorners, ih]

theorem splitCorners_corner : ∀ (s : List CTok) (k : ℕ) (X : List CTok), (∀ t ∈ s, t.notCorner = true) →
    splitCorners (s ++ CTok.corner k :: X) = s :: splitCorners X
  | [], k, X, _ => rfl
  | t :: s, k, X, h => by
    have ih := splitCorners_corner s k X fun u hu => h u (List.mem_cons_of_mem _ hu)
    cases t with
    | corner c => simp [CTok.notCorner] at h
    | item it => simp only [List.cons_append, splitCorners, ih]
    | gap p => simp only [List.cons_append, splitCorners, ih]

theorem exists_first_corner : ∀ X : List CTok, (∃ x ∈ X, x.notCorner = false) →
    ∃ s k Y, X = s ++ CTok.corner k :: Y ∧ ∀ t ∈ s, t.notCorner = true
  | [], h => by simp at h
  | t :: X, h => by
    cases t with
    | corner c => exact ⟨[], c, X, rfl, by simp⟩
    | item it =>
      obtain ⟨s, k, Y, e, hs⟩ := exists_first_corner X (by
        obtain ⟨x, hx, hx'⟩ := h
        rcases List.mem_cons.mp hx with rfl | hx
        · simp [CTok.notCorner] at hx'
        · exact ⟨x, hx, hx'⟩)
      exact ⟨.item it :: s, k, Y, by rw [e]; rfl, by
        intro u hu; rcases List.mem_cons.mp hu with rfl | hu
        · rfl
        · exact hs u hu⟩
    | gap p =>
      obtain ⟨s, k, Y, e, hs⟩ := exists_first_corner X (by
        obtain ⟨x, hx, hx'⟩ := h
        rcases List.mem_cons.mp hx with rfl | hx
        · simp [CTok.notCorner] at hx'
        · exact ⟨x, hx, hx'⟩)
      exact ⟨.gap p :: s, k, Y, by rw [e]; rfl, by
        intro u hu; rcases List.mem_cons.mp hu with rfl | hu
        · rfl
        · exact hs u hu⟩

theorem splitInr_legs_inr {L M : List Decision.Even.Open.Item} {k : ℕ} (hL : ∀ x ∈ L, IsLeg x) :
    splitInr (L ++ Sum.inr k :: M) = L :: splitInr M := by
  obtain ⟨s, ss, h₁, h₂⟩ := splitInr_append_inl L (Sum.inr k :: M) hL
  simp only [splitInr, List.cons.injEq] at h₁
  obtain ⟨rfl, rfl⟩ := h₁
  simpa using h₂

/-- The old contour of a sector without corners carries legs only. -/
theorem Dec.legs {ws : WordProgram} {g : Naming} {pre : List Decision.Even.Open.Item} {s : List CTok}
    {As : List (List Decision.Even.Open.Item)} {cs : List (Option ℕ × List ℕ × List ℕ)} (h : Dec ws g pre s As cs)
    (hs : ∀ x ∈ s, x.notCorner = true) : ∀ x ∈ As.flatten, IsLeg x := by
  obtain ⟨R, hR⟩ := h.prefix
  intro x hx
  have hx' := CupsIn.subset (h.cupsIn R hR) x hx
  exact tokLegs_legs ws g s hs x (by rw [hR]; exact List.mem_append_right _ hx')

/-- **A run decomposition cut at all its corners**: each sector has its own, the old contour cut at the corners is the
list of their old contours, and the cups are theirs in order. -/
theorem Dec.sectors {ws : WordProgram} {g : Naming} : ∀ (n : ℕ) {pre : List Decision.Even.Open.Item} {X : List CTok}
    {As : List (List Decision.Even.Open.Item)} {cs : List (Option ℕ × List ℕ × List ℕ)}, X.length ≤ n →
    Dec ws g pre X As cs → pre = [] →
    ∃ L : List (List (List Decision.Even.Open.Item) × List (Option ℕ × List ℕ × List ℕ)),
      List.Forall₂ (fun (sec : List CTok) p => Dec ws g [] sec p.1 p.2)
        (splitCorners X) L ∧
      splitInr As.flatten = L.map (fun p => p.1.flatten) ∧ cs = (L.map Prod.snd).flatten
  | n, pre, X, As, cs, hn, h, hpre => by
    by_cases hc : ∃ x ∈ X, x.notCorner = false
    · obtain ⟨s, k, Y, rfl, hs⟩ := exists_first_corner X hc
      subst hpre
      obtain ⟨As₁, cs₁, As₂, cs₂, d₁, d₂, e₁, e₂⟩ := h.split (by simp) s k Y rfl hs
      cases n with
      | zero => simp at hn
      | succ n =>
        obtain ⟨L, h₁, h₂, h₃⟩ := Dec.sectors n (X := Y) (by simp at hn; omega) d₂ rfl
        refine ⟨(As₁, cs₁) :: L, ?_, ?_, ?_⟩
        · rw [splitCorners_corner s k Y hs]
          exact .cons d₁ h₁
        · rw [e₁, splitInr_legs_inr (d₁.legs hs), h₂]
          rfl
        · rw [e₂, h₃]
          rfl
    · push_neg at hc
      have hc' : ∀ x ∈ X, x.notCorner = true := fun x hx => by
        have := hc x hx
        cases h' : x.notCorner
        · exact absurd h' this
        · rfl
      refine ⟨[(As, cs)], ?_, ?_, by simp⟩
      · rw [splitCorners_free' X hc']
        subst hpre
        exact .cons h .nil
      · rw [splitInr_inl _ (h.legs hc')]
        rfl

/-! ## The contour of the cleared tree as runs -/

mutual
theorem RTree.toks_notGap : ∀ t : RTree, ∀ x ∈ t.toks, x.notGap = true
  | .equality cs => RForest.toks_notGap cs
  | .crossing key p _ c => by
    intro x hx
    simp only [RTree.toks, List.mem_cons, List.mem_append, List.mem_singleton, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | hx | rfl
    · rfl
    · exact RTree.toks_notGap c x hx
    · rfl
  | .readout _ _ _ _ => by intro x hx; simp only [RTree.toks, List.mem_singleton] at hx; subst hx; rfl
  | .corner _ => by intro x hx; simp only [RTree.toks, List.mem_singleton] at hx; subst hx; rfl

theorem RForest.toks_notGap : ∀ cs : RForest, ∀ x ∈ cs.toks, x.notGap = true
  | .nil => by simp [RForest.toks]
  | .cons t rest => by
    intro x hx
    simp only [RForest.toks, List.mem_append] at hx
    rcases hx with hx | hx
    · exact RTree.toks_notGap t x hx
    · exact RForest.toks_notGap rest x hx
end

theorem cupBlock_lengths {ps : StripStack} {block : List (List ℕ × List ℕ)} (hb : BlockOK ps block) :
    (cupBlock ps block).2.1.length = (cupBlock ps block).1.length ∧
      (cupBlock ps block).2.2.length = (cupBlock ps block).1.length := by
  induction hb with
  | nil => exact ⟨rfl, rfl⟩
  | cons h _ ih =>
    simp only [cupBlock, List.map_cons, List.reverse_cons, List.flatten_append, List.length_append,
      List.flatten_cons, List.flatten_nil, List.append_nil] at ih ⊢
    exact ⟨by rw [ih.1, h.1], by rw [ih.2, h.2]⟩

/-- **The two sides of every cup of a normal form have the length of its string.** -/
theorem pushes_cups_lengths : ∀ {ps : StripStack} {X : CTree} {ch : List CTree}
    {cu : List (Word × List ℕ × List ℕ)}, Pushes ps X ch cu →
    ∀ x ∈ cu, x.2.1.length = x.1.length ∧ x.2.2.length = x.1.length := by
  intro ps X ch cu h
  induction h with
  | leaf | decoder | nil => simp
  | strip _ _ _ _ _ _ _ _ ih => exact ih
  | one _ _ _ _ _ ih => exact ih
  | cons ps c c' cs block chains chains' cups cups' hb _ _ ih₁ ih₂ =>
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact ih₁ x hx
    · rcases List.mem_cons.mp hx with rfl | hx
      · exact cupBlock_lengths hb
      · exact ih₂ x hx

/-- **The contour of the cleared tree cut at its gaps**: when the chains of the record spell the chains of the state,
the gaps carry the strings of the cups and the chains of the state are cut at their cups, the contour of the record
decomposes into runs with the middle parts of the chains. -/
theorem dec_chains (ws : WordProgram) (g : Naming) : ∀ (chR : List RTree) (chS : List CTree)
    (gp : List (Option ℕ)) (cu : List (Word × List ℕ × List ℕ)) (ms : List (List Decision.Even.Open.Item))
    (k : List Decision.Even.Open.Item),
    List.Forall₂ (fun (rc : RTree) (c : CTree) => rc.toks.flatMap (tokLegs ws g) = c.items) chR chS →
    List.Forall₂ (fun (o : Option ℕ) (x : Word × List ℕ × List ℕ) => gapWord ws o = x.1 ∧
      x.2.1.length = x.1.length ∧ x.2.2.length = x.1.length) gp cu →
    ChainSplit k [] chS cu ms →
    Dec ws g k (chainToks chR gp) ms (List.zipWith (fun o x => (o, x.2.1, x.2.2)) gp cu)
  | [rc], [c], [], [], [m], k, .cons h₁ .nil, .nil, hs => by
    simp only [ChainSplit, List.append_nil] at hs
    exact .last k m rc.toks (by rw [h₁, hs]) (RTree.toks_notGap rc)
  | rc :: rc' :: rcs, c :: c' :: cs, o :: os, x :: xs, m :: ms, k, .cons h₁ hR, .cons ho hG, hs => by
    obtain ⟨hc, hs'⟩ := hs
    have ih := dec_chains ws g (rc' :: rcs) (c' :: cs) os xs ms _ hR hG hs'
    exact .gap k m x.2.1 x.2.2 rc.toks o _ _ _ (by rw [h₁, hc]) (RTree.toks_notGap rc)
      (by rw [ho.1, ho.2.1]) (by rw [ho.2.2, ho.2.1]) ih
  | [], _, _, _, _, _, h, _, _ => by cases h; simp [ChainSplit] at *
  | [_], [_], _ :: _, _, _, _, _, hG, hs => by
    cases hG with
    | cons _ _ => simp [ChainSplit] at hs
  | [_], [_], [], [], [], _, _, _, hs => by simp [ChainSplit] at hs
  | [_], [_], [], [], _ :: _ :: _, _, _, _, hs => by simp [ChainSplit] at hs
  | [_], _ :: _ :: _, _, _, _, _, h, _, _ => by cases h with | cons _ h' => cases h'
  | _ :: _ :: _, [_], _, _, _, _, h, _, _ => by cases h with | cons _ h' => cases h'
  | _ :: _ :: _, _ :: _ :: _, [], _, _, _, _, hG, hs => by
    cases hG; simp [ChainSplit] at hs
  | _ :: _ :: _, _ :: _ :: _, _ :: _, cu, [], _, _, _, hs => by
    cases cu <;> simp [ChainSplit] at hs
  | _ :: _ :: _, [], _, _, _, _, h, _, _ => by cases h
  | [_], [], _, _, _, _, h, _, _ => by cases h

/-- **The cups of a sector, read with their blocks**: each placed cup carries the node of its gap and the block of its
cup, whose two sides have the length of the string of the node. -/
theorem Dec.zip_cups {ws : WordProgram} {g : Naming} : ∀ {pre : List Decision.Even.Open.Item} {s : List CTok}
    {As : List (List Decision.Even.Open.Item)} {cs : List (Option ℕ × List ℕ × List ℕ)}, Dec ws g pre s As cs →
    ∀ n, (secCups ws s n).length = (blocksOf cs).length ∧
      ∀ c ∈ (secCups ws s n).zip (blocksOf cs), ∃ yf ys, (some c.1.2, yf, ys) ∈ cs ∧ c.2 = yf ++ ys.reverse ∧
        (ws.word c.1.2).length = yf.length ∧ ys.length = yf.length
  | _, _, _, _, .last pre A t ht hng, n => by
    have hs : secCups ws t n = [] := by
      have := secCups_noGap ws g t [] n hng
      simpa [secCups] using this
    simp [hs, blocksOf]
  | _, _, _, _, .gap pre A yf ys t o rest As cs ht hng hw hys hd, n => by
    rw [secCups_noGap ws g t _ n hng]
    obtain ⟨ih₁, ih₂⟩ := Dec.zip_cups hd
      (n + (itemLegs (t.flatMap (tokLegs ws g))).length)
    cases o with
    | none =>
      simp only [secCups, blocksOf_none]
      refine ⟨ih₁, fun c hc => ?_⟩
      obtain ⟨yf', ys', h₁, h₂⟩ := ih₂ c hc
      exact ⟨yf', ys', List.mem_cons_of_mem _ h₁, h₂⟩
    | some P =>
      simp only [secCups, blocksOf_some, List.length_cons, List.zip_cons_cons, List.mem_cons]
      refine ⟨by rw [ih₁], fun c hc => ?_⟩
      rcases hc with rfl | hc
      · exact ⟨yf, ys, Or.inl rfl, rfl, hw, hys⟩
      · obtain ⟨yf', ys', h₁, h₂⟩ := ih₂ c hc
        exact ⟨yf', ys', Or.inr h₁, h₂⟩

end SymPlGH.Paper.Section14Record
