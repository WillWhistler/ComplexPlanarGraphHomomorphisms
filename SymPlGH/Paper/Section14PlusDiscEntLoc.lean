module

public import SymPlGH.Paper.Section14PlusDiscEntInv
public import SymPlGH.Paper.Section14PlusDiscEntLift
public import SymPlGH.Paper.Section14PlusDiscReaderFixed
public import SymPlGH.Paper.Section14PlusDiscLetterMapLeafSim
public import SymPlGH.Paper.Section14RecordPlusRunsFormComp

/-!
# The typed letters of the images at a local tensor (Section 14.10, Lemma 14.47)

A local tensor of a fixed node stands in `D⁺` at the leaf `o` and in the written-out disc of the root at the leaf of
its root entry, the letter map moving its letters by the difference of the two leaves. Where the two right lifts agree,
the typed letters at the same places of the same expression are the same (`Record.entSim_loc`, from the move of the
leaves of an expression, `leafEntry_move`).

The right lift of the local tensor in the disc of the root is read along its path (`posAtL_flatten_sub`, `tLift`): a cup
placed later in the front of the disc keeps it (`discInsE_lift`, from `Disc.insT_tLift`), and appending the rest of a
construction (C1) moves it by the output permutation of the rest (`tLift_append`). So at every seat of a fixed node
where the right lifts of the parts agree with that of its expansion, the typed letters of the expansion are at their
images (`Record.entInv_fixedShape`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.Evaluation.Odd.Record SymPlGH.NativeOwner
open SymPlGH.Paper.Section14Composite SymPlGH.Paper.Decorations
open PlanarCounting.Statement (ExactFieldPresentation)

section Move

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  {T : LiftedLetters RT R₀.letters H} {inProgram outP : CExpr R₀.signature → H} {X : CompressedExpansion R₀.signature}
  {ws : WordProgram}

/-- **The leaves of an expression from a later first leaf** are those from the earlier one, moved. -/
theorem leafInfo_shift : ∀ (ρ : H) (c : CExpr R₀.signature) (o k : ℕ),
    leafInfo (outP := outP) ρ c (o + k) = (leafInfo (outP := outP) ρ c o).map fun e => (e.1 + k, e.2)
  | ρ, .comp f g, o, k => by
      simp only [leafInfo, List.map_append]
      rw [leafInfo_shift ρ f o k, show o + k + leafCount f = (o + leafCount f) + k by omega, leafInfo_shift ρ g _ k]
  | ρ, .tensor f g, o, k => by
      simp only [leafInfo, List.map_append]
      rw [leafInfo_shift _ f o k, show o + k + leafCount f = (o + leafCount f) + k by omega, leafInfo_shift ρ g _ k]
  | _, .occ _, _, _ | _, .read _, _, _ | _, .select _, _, _ | _, .identity _, _, _
  | _, .cup _, _, _ | _, .cap _, _, _ | _, .table _ _ _, _, _ => by simp [leafInfo]

theorem leafEntry_shift_up {ρ : H} {c : CExpr R₀.signature} {o k : ℕ} {x : ℕ × ℕ} {a : Fin RT.letters}
    (h : LeafEntry T inProgram outP X ws ρ c o x a) : LeafEntry T inProgram outP X ws ρ c (o + k) (x.1 + k, x.2) a := by
  obtain ⟨e, he, m, hm⟩ := h
  refine ⟨(e.1 + k, e.2), by rw [leafInfo_shift]; exact List.mem_map_of_mem he, m, ?_⟩
  rcases hm with ⟨hx, hw⟩ | ⟨hx, hw⟩
  · left
    refine ⟨?_, hw⟩
    obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.mp hx
    rw [runSrc_shift, List.getElem?_map, hy]
    rfl
  · right
    refine ⟨?_, hw⟩
    obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.mp hx
    rw [runTgt_shift, List.getElem?_map, hy]
    rfl

theorem leafEntry_shift_down {ρ : H} {c : CExpr R₀.signature} {o k : ℕ} {x : ℕ × ℕ} {a : Fin RT.letters}
    (h : LeafEntry T inProgram outP X ws ρ c (o + k) x a) : LeafEntry T inProgram outP X ws ρ c o (x.1 - k, x.2) a := by
  obtain ⟨e, he, m, hm⟩ := h
  rw [leafInfo_shift] at he
  obtain ⟨e0, he0, rfl⟩ := List.mem_map.mp he
  refine ⟨e0, he0, m, ?_⟩
  rcases hm with ⟨hx, hw⟩ | ⟨hx, hw⟩
  · left
    refine ⟨?_, hw⟩
    simp only at hx
    rw [runSrc_shift, List.getElem?_map] at hx
    cases hy : (runSrc ws e0.2.1 e0.1)[m]? with
    | none => rw [hy] at hx; cases hx
    | some y =>
        rw [hy] at hx
        simp only [Option.map_some, Option.some.injEq, shiftLB, shiftL] at hx
        subst hx
        simp
  · right
    refine ⟨?_, hw⟩
    simp only at hx
    rw [runTgt_shift, List.getElem?_map] at hx
    cases hy : (runTgt ws e0.2.1 e0.1)[m]? with
    | none => rw [hy] at hx; cases hx
    | some y =>
        rw [hy] at hx
        simp only [Option.map_some, Option.some.injEq, shiftLB, shiftL] at hx
        subst hx
        simp

/-- **A typed letter of an expression from the first leaf `o` is one from any other first leaf `o'`**, at the letter
moved by the difference of the two leaves. -/
theorem leafEntry_move {ρ : H} {c : CExpr R₀.signature} {o o' : ℕ} {x : ℕ × ℕ} {a : Fin RT.letters}
    (h : LeafEntry T inProgram outP X ws ρ c o x a) :
    LeafEntry T inProgram outP X ws ρ c o' (o' + (x.1 - o), x.2) a := by
  have h0 := leafEntry_shift_down (o := 0) (k := o) (by simpa using h)
  have h1 := leafEntry_shift_up (k := o') h0
  simpa [Nat.add_comm] using h1

/-- The letters of a typed letter of an expression lie in its leaves. -/
theorem leafEntry_bounds {ρ : H} {c : CExpr R₀.signature} {o : ℕ} {x : ℕ × ℕ} {a : Fin RT.letters}
    (h : LeafEntry T inProgram outP X ws ρ c o x a) : o ≤ x.1 ∧ x.1 < o + leafCount c := by
  obtain ⟨e, he, m, hm⟩ := h
  have hx : x.1 = e.1 := leafEntry_offset (RT := RT) (a := a) (outP := outP) (ws := ws) he (by
    rcases hm with ⟨hx, -⟩ | ⟨hx, -⟩
    · exact Or.inl hx
    · exact Or.inr hx)
  have := leafInfo_range (outP := outP) ρ c o e he
  omega

end Move

section Along

variable {P : PlusData} {Cat : PlusCatalogue P} {ws : WordProgram} {H : Type} [Group H]
  {outP : CExpr P.R.signature → H}

/-- **A part at a path of a written-out term sits there with the right lift read along the path.** -/
theorem posAtL_flatten_sub {ρ : H} {c : CExpr P.R.signature} :
    ∀ (p : List Step) (t u : Term Letter (Section14Composite.Piece P)) (o i vb : ℕ) (l : H),
      PosAtL outP ρ c (flatten Cat ws t) o i vb l → t.sub p = some u →
      ∃ i' vb', PosAtL outP ρ c (flatten Cat ws u) (compressedBase (flatten Cat ws t) p o) i' vb'
        (tLift (fun s => outP (flatten Cat ws s)) t p l)
  | [], t, u, o, i, vb, l, h, hs => by
      simp only [Term.sub, Option.some.injEq] at hs
      subst hs
      exact ⟨i, vb, by simpa [compressedBase, tLift_nil] using h⟩
  | Step.compL :: p, .comp f g, u, o, i, vb, l, h, hs => by
      have h' : PosAtL outP ρ c (.comp (flatten Cat ws f) (flatten Cat ws g)) o i vb l := h
      simpa [compressedBase, tLift, flatten] using posAtL_flatten_sub p f u _ _ _ _ h'.compL hs
  | Step.compR :: p, .comp f g, u, o, i, vb, l, h, hs => by
      have h' : PosAtL outP ρ c (.comp (flatten Cat ws f) (flatten Cat ws g)) o i vb l := h
      simpa [compressedBase, tLift, flatten] using posAtL_flatten_sub p g u _ _ _ _ h'.compR hs
  | Step.tens_l :: p, .tensor f g, u, o, i, vb, l, h, hs => by
      have h' : PosAtL outP ρ c (.tensor (flatten Cat ws f) (flatten Cat ws g)) o i vb l := h
      simpa [compressedBase, tLift, flatten] using posAtL_flatten_sub p f u _ _ _ _ h'.tens_l hs
  | Step.tens_r :: p, .tensor f g, u, o, i, vb, l, h, hs => by
      have h' : PosAtL outP ρ c (.tensor (flatten Cat ws f) (flatten Cat ws g)) o i vb l := h
      simpa [compressedBase, tLift, flatten] using posAtL_flatten_sub p g u _ _ _ _ h'.tens_r hs
  | Step.compL :: _, .atom _, _, _, _, _, _, _, hs | Step.compR :: _, .atom _, _, _, _, _, _, _, hs
  | Step.tens_l :: _, .atom _, _, _, _, _, _, _, hs | Step.tens_r :: _, .atom _, _, _, _, _, _, _, hs
  | Step.compL :: _, .ident _, _, _, _, _, _, _, hs | Step.compR :: _, .ident _, _, _, _, _, _, _, hs
  | Step.tens_l :: _, .ident _, _, _, _, _, _, _, hs | Step.tens_r :: _, .ident _, _, _, _, _, _, _, hs
  | Step.compL :: _, .tensor _ _, _, _, _, _, _, _, hs | Step.compR :: _, .tensor _ _, _, _, _, _, _, _, hs
  | Step.tens_l :: _, .comp _ _, _, _, _, _, _, _, hs | Step.tens_r :: _, .comp _ _, _, _, _, _, _, _, hs => by
      simp [Term.sub] at hs

end Along

section Append

variable {W A : Type} {K : Kinds W A} {H : Type} [Group H] {out : Term W A → H}
  (hid : out (.ident []) = 1) (hmul : ∀ f g, out (.tensor f g) = out g * out f)
include hid hmul

theorem out_append : ∀ (b B : Body W A), out ((b.append B).term K) = out (B.term K) * out (b.term K)
  | .nil, B => by simp [Body.append, Body.term, hid]
  | .disc d r, B => by simp [Body.append, Body.term, hmul, out_append r B, mul_assoc]
  | .leg w r, B => by simp [Body.append, Body.term, hmul, out_append r B, mul_assoc]

/-- **Appending the rest of a construction (C1) moves the right lift of a map of the kinds of the first part** by the
output permutation of the rest. -/
theorem tLift_append : ∀ (b B : Body W A) (p : List Step) (a : A) (l : H), (b.term K).sub p = some (.atom a) →
    tLift out ((b.append B).term K) p l = tLift out (b.term K) p (permLift (out (B.term K)) l)
  | .nil, _, p, a, _, h => by simp only [Body.term] at h; exact absurd h (ident_sub_ne_atom [] a p)
  | .disc d r, B, p, a, l, h => by
      rcases p with _ | ⟨s, p⟩
      · simp [Body.term, Term.sub] at h
      cases s
      · simp [Body.term, Term.sub] at h
      · simp [Body.term, Term.sub] at h
      · simp only [Body.append, Body.term, tLift]
        rw [out_append hid hmul r B]
        simp [permLift, mul_inv_rev, mul_assoc]
      · simp only [Body.term, Term.sub] at h
        simp only [Body.append, Body.term, tLift]
        exact tLift_append r B p a l h
  | .leg w r, B, p, a, l, h => by
      rcases p with _ | ⟨s, p⟩
      · simp [Body.term, Term.sub] at h
      cases s
      · simp [Body.term, Term.sub] at h
      · simp [Body.term, Term.sub] at h
      · exact absurd h (by simpa [Body.term, Term.sub] using ident_sub_ne_atom w a p)
      · simp only [Body.term, Term.sub] at h
        simp only [Body.append, Body.term, tLift]
        exact tLift_append r B p a l h

omit hid hmul in
theorem parts_body_append : ∀ (b B : Body W A), ((b.append B).term K).parts = (b.term K).parts ++ (B.term K).parts
  | .nil, B => by simp [Body.append, Body.term, Term.parts]
  | .disc d r, B => by simp [Body.append, Body.term, Term.parts, parts_body_append r B]
  | .leg w r, B => by simp [Body.append, Body.term, Term.parts, parts_body_append r B]

end Append

section Follow

variable {W A : Type} {K : Kinds W A} {H : Type} [Group H] {out : Term W A → H}
  {π : Type} {isDisc : π → Bool} {splitAt : ℕ → π → Option (π × π)} {cutAt : ℕ → ℕ → π → Option (π × π)}
  (hid : out (.ident []) = 1) (hcup : ∀ X, out (.atom (K.cup X)) = 1)
  (hmul : ∀ f g, out (.tensor f g) = out g * out f)
  {okA : A → Prop} {okW : List W → Prop}
  (hins : ∀ (b : Body W A) n X, okW X → (∀ a ∈ (b.term K).parts, okA a) →
    out ((b.insertCup K n X).term K) = out (b.term K))
  (hidIns : ∀ (L : List W) n X, okW X → out (.ident (L.take n ++ (X ++ dualStr K X) ++ L.drop n)) = out (.ident L))
  (hprev : ∀ X, okA (K.cup X) → okW X)
include hid hcup hmul hins hidIns hprev

/-- One cup placed in a disc: an entry of a map of the kinds that no split moves has a moved entry reading the same map
at the same right lift. -/
theorem insEL_lift {F : Disc W A} {E' : List (List Step × List W × (List Step × ℕ × π))} (n : ℕ) (X : List W)
    (k : List Step × ℕ × π) {e₁ : List Step × List W × (List Step × ℕ × π)} (he₁ : e₁ ∈ E')
    (hd : isDisc e₁.2.2.2.2 = false) (hs : ∀ m, splitAt m e₁.2.2.2.2 = none)
    {a : A} (ha : (F.term K).sub (e₁.1 ++ e₁.2.2.1) = some (.atom a))
    (hok : ∀ c ∈ ((F.insertCup K n X).term K).parts, okA c) :
    ∃ e' ∈ insEL K isDisc splitAt cutAt F n X k E', e'.2.2.2 = e₁.2.2.2 ∧
      ((F.insertCup K n X).term K).sub (e'.1 ++ e'.2.2.1) = some (.atom a) ∧
      ∀ l, tLift out ((F.insertCup K n X).term K) (e'.1 ++ e'.2.2.1) l = tLift out (F.term K) (e₁.1 ++ e₁.2.2.1) l := by
  refine ⟨(Disc.insT K F n X (e₁.1 ++ e₁.2.2.1), e₁.2.1, ([], e₁.2.2.2)), ?_, rfl, ?_, fun l => ?_⟩
  · refine List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨e₁, he₁, ?_⟩)
    unfold insEnt
    simp only [hd, Bool.false_eq_true, ite_false]
    split
    · simp [hs]
    · simp
  · simpa using Disc.insT_atom (K := K) F n X _ a ha
  · have hX := hprev X (hok _ ((parts_insertCup_iff K F n X _).mpr (.inr rfl)))
    simpa using Disc.insT_tLift hid hcup hmul hins hidIns F n X _ a l hX
      (fun c hc => hok c ((parts_insertCup_iff K F n X c).mpr (.inl hc))) ha

/-- One cup placed in a construction (C1), as `insEL_lift`. -/
theorem bodyInsEL_lift {B : Body W A} {E' : List (List Step × List W × (List Step × ℕ × π))} (n : ℕ) (X : List W)
    (k : List Step × ℕ × π) {e₁ : List Step × List W × (List Step × ℕ × π)} (he₁ : e₁ ∈ E')
    (hd : isDisc e₁.2.2.2.2 = false) (hs : ∀ m, splitAt m e₁.2.2.2.2 = none)
    {a : A} (ha : (B.term K).sub (e₁.1 ++ e₁.2.2.1) = some (.atom a))
    (hok : ∀ c ∈ ((B.insertCup K n X).term K).parts, okA c) :
    ∃ e' ∈ bodyInsEL K isDisc splitAt cutAt B n X k E', e'.2.2.2 = e₁.2.2.2 ∧
      ((B.insertCup K n X).term K).sub (e'.1 ++ e'.2.2.1) = some (.atom a) ∧
      ∀ l, tLift out ((B.insertCup K n X).term K) (e'.1 ++ e'.2.2.1) l = tLift out (B.term K) (e₁.1 ++ e₁.2.2.1) l := by
  refine ⟨(Body.insT K B n X (e₁.1 ++ e₁.2.2.1), e₁.2.1, ([], e₁.2.2.2)), ?_, rfl, ?_, fun l => ?_⟩
  · refine List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨e₁, he₁, ?_⟩)
    unfold bodyInsEnt
    simp only [hd, Bool.false_eq_true, ite_false]
    split
    · simp [hs]
    · simp
  · simpa using Body.insT_atom (K := K) B n X _ a ha
  · have hX := hprev X (hok _ ((parts_body_insertCup_iff K B n X _).mpr (.inr rfl)))
    simpa using Body.insT_tLift hid hcup hmul hins hidIns B n X _ a l hX
      (fun c hc => hok c ((parts_body_insertCup_iff K B n X c).mpr (.inl hc))) ha

/-- **An entry of a map of the kinds follows the map through the cups placed later in a disc, with its right lift.** -/
theorem discInsE_lift {d F : Disc W A} {E E' : List (List Step × List W × (List Step × ℕ × π))} {σ : ℕ → ℕ}
    (h : DiscInsE K isDisc splitAt cutAt d E F E' σ) {e : List Step × List W × (List Step × ℕ × π)} (he : e ∈ E)
    (hd : isDisc e.2.2.2.2 = false) (hs : ∀ m, splitAt m e.2.2.2.2 = none)
    {a : A} (ha : (d.term K).sub (e.1 ++ e.2.2.1) = some (.atom a)) (hF : ∀ c ∈ (F.term K).parts, okA c) :
    ∃ e' ∈ E', e'.2.2.2 = e.2.2.2 ∧ (F.term K).sub (e'.1 ++ e'.2.2.1) = some (.atom a) ∧
      ∀ l, tLift out (F.term K) (e'.1 ++ e'.2.2.1) l = tLift out (d.term K) (e.1 ++ e.2.2.1) l := by
  induction h with
  | refl => exact ⟨e, he, rfl, ha, fun _ => rfl⟩
  | @cup F₀ _ _ _ n X k _ _ _ _ ih =>
      obtain ⟨e₁, he₁, hk₁, ha₁, hl₁⟩ := ih he (fun c hc => hF c ((parts_insertCup_iff K F₀ n X c).mpr (.inl hc)))
      obtain ⟨e', he', hk', ha', hl'⟩ := insEL_lift hid hcup hmul hins hidIns hprev n X k he₁ (by rw [hk₁]; exact hd)
        (by rw [hk₁]; exact hs) ha₁ hF
      exact ⟨e', he', hk'.trans hk₁, ha', fun l => (hl' l).trans (hl₁ l)⟩

/-- **An entry of a map of the kinds follows the map through the cups placed later in a construction (C1), with its
right lift.** -/
theorem bodyInsE_lift {b B : Body W A} {E E' : List (List Step × List W × (List Step × ℕ × π))} {σ : ℕ → ℕ}
    (h : BodyInsE K isDisc splitAt cutAt b E B E' σ) {e : List Step × List W × (List Step × ℕ × π)} (he : e ∈ E)
    (hd : isDisc e.2.2.2.2 = false) (hs : ∀ m, splitAt m e.2.2.2.2 = none)
    {a : A} (ha : (b.term K).sub (e.1 ++ e.2.2.1) = some (.atom a)) (hF : ∀ c ∈ (B.term K).parts, okA c) :
    ∃ e' ∈ E', e'.2.2.2 = e.2.2.2 ∧ (B.term K).sub (e'.1 ++ e'.2.2.1) = some (.atom a) ∧
      ∀ l, tLift out (B.term K) (e'.1 ++ e'.2.2.1) l = tLift out (b.term K) (e.1 ++ e.2.2.1) l := by
  induction h with
  | refl => exact ⟨e, he, rfl, ha, fun _ => rfl⟩
  | @cup F₀ _ _ _ n X k _ _ _ _ ih =>
      obtain ⟨e₁, he₁, hk₁, ha₁, hl₁⟩ := ih he (fun c hc => hF c ((parts_body_insertCup_iff K F₀ n X c).mpr (.inl hc)))
      obtain ⟨e', he', hk', ha', hl'⟩ := bodyInsEL_lift hid hcup hmul hins hidIns hprev n X k he₁ (by rw [hk₁]; exact hd)
        (by rw [hk₁]; exact hs) ha₁ hF
      exact ⟨e', he', hk'.trans hk₁, ha', fun l => (hl' l).trans (hl₁ l)⟩

end Follow

section Loc

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit} {r : Record}
  {leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature} {cands : Bool → List Letter}
  {ext : ExtLetterEs} {extMap : ℕ → ℕ → ℕ → List ℕ → ℕ × ℕ → Option (ℕ × ℕ)}
  {RT : RecordDatum P.L} {H : Type} [Group H] {T : LiftedLetters RT P.R.letters H}
  {inProgram outP : CExpr P.R.signature → H} {X : CompressedExpansion P.R.signature} {U : ℕ × ℕ → Prop}
  {Δr : Disc Letter (Section14Composite.Piece P)}

set_option quotPrecheck false
set_option hygiene false

local notation "𝐖" => Cat.plusProgram r.program
local notation "𝐊" => plusKinds Cat r.program
local notation "𝐜𝐃" => flatten Cat r.program (Δr.term (𝐊))
local notation "𝐄" => (Record.letterEs' Cat K r leg cands ext r.rootNode 0).1
local notation "𝐌" => Record.letterMapD' Cat K r leg cands ext extMap 𝐜𝐃
local notation "𝐄𝐒" => Record.EntSim Cat K r leg cands ext extMap T inProgram outP X U Δr
local notation "𝐨𝐮𝐭" => fun (s : Term Letter (Section14Composite.Piece P)) => outP (flatten Cat r.program s)

/-- **An expression standing in `D⁺` and in the written-out disc of the root at the same right lift**, the letter map
moving its letters by the difference of the two leaves, has its typed letters at their images. -/
theorem Record.entSim_loc {t : CExpr P.R.signature} {o oD iD vbD : ℕ} {l : H}
    (hD : PosAtL outP 1 (𝐜𝐃) t oD iD vbD l)
    (hmap : ∀ x : ℕ × ℕ, U x → o ≤ x.1 → x.1 < o + leafCount t → 𝐌 x = (oD + (x.1 - o), x.2)) :
    𝐄𝐒 t o l := by
  intro x a hx ha
  have hb := leafEntry_bounds ha
  refine ⟨a, ?_, rfl⟩
  rw [hmap x hx hb.1 hb.2]
  exact LeafEntry.mono (leafInfo_sub_of_posAtL hD) (leafEntry_move ha)

variable {extCov : ℕ → ℕ → List ℕ → ℕ × ℕ → Prop}

/-- **The step of a fixed node**: its parts those of its local tensor `xAt i` with the legs `U'`, `V'`, its letter
entries those of the local tensor in its three parts, where the cups and the empty identity have output permutation `1`,
the output permutations of a tensor product compose, and a placed cup changes neither the output permutation of a
construction (C1) nor that of the identity of a string. -/
theorem Record.entInv_fixedShape {i o : ℕ} {U' V' : Word}
    (hext : ∀ base o tag args x y, extMap base o tag args x = some y → extCov o tag args x)
    (hap : 𝐄.Pairwise (CoverApart extCov))
    (hparts : Record.partsAt' Cat leg cands K r i = localParts (Record.xAt Cat K r i) U' V')
    (hE : Record.letterEs' Cat K r leg cands ext i o =
      ([partL [Step.compL] o (.loc (leafCount (Record.xAt Cat K r i)))],
        [partL [Step.tens_l, Step.compL] o (.loc (leafCount (Record.xAt Cat K r i)))],
        [partL [] o (.loc (leafCount (Record.xAt Cat K r i)))]))
    (hid : 𝐨𝐮𝐭 (.ident []) = 1) (hcup : ∀ X, 𝐨𝐮𝐭 (.atom ((𝐊).cup X)) = 1)
    (hmul : ∀ f g, 𝐨𝐮𝐭 (.tensor f g) = 𝐨𝐮𝐭 g * 𝐨𝐮𝐭 f)
    {okA : Section14Composite.Piece P → Prop} {okW : Word → Prop}
    (hins : ∀ (b : Body Letter (Section14Composite.Piece P)) n X, okW X → (∀ c ∈ (b.term 𝐊).parts, okA c) →
      𝐨𝐮𝐭 ((b.insertCup 𝐊 n X).term 𝐊) = 𝐨𝐮𝐭 (b.term 𝐊))
    (hidIns : ∀ (L : Word) n X, okW X → 𝐨𝐮𝐭 (.ident (L.take n ++ (X ++ dualStr 𝐊 X) ++ L.drop n)) = 𝐨𝐮𝐭 (.ident L))
    (hprev : ∀ X, okA ((𝐊).cup X) → okW X)
    (hokF : ∀ Pth F, FamDiscAt Δr Pth F → ∀ c ∈ (F.term 𝐊).parts, okA c) :
    Record.EntInv Cat K r leg cands ext extMap T inProgram outP X U Δr i o := by
  have hmapOf : ∀ {e0 : LetterEntry}, e0 ∈ 𝐄 → e0.2.2.2 = (o, .loc (leafCount (Record.xAt Cat K r i))) →
      ∀ x : ℕ × ℕ, U x → o ≤ x.1 → x.1 < o + leafCount (Record.xAt Cat K r i) →
        𝐌 x = (compressedBase (𝐜𝐃) (e0.1 ++ e0.2.2.1) 0 + (x.1 - o), x.2) := by
    intro e0 he0 hk x _ hlo hhi
    obtain ⟨p0, w0, q0, o0, k0⟩ := e0
    simp only [Prod.mk.injEq] at hk
    obtain ⟨h1, h2⟩ := hk
    subst o0 k0
    exact letterMapD'_loc_apart (extMap := extMap) hext hap he0 rfl hlo hhi
  refine ⟨?_, ?_, ?_⟩
  · -- a seat of the disc
    intro iT vbT lT hT Pth F σ E' hl iD vbD lD hD hlt
    obtain ⟨Δ, hΔ, hfam, hh, hroot⟩ := hl
    rw [hparts] at hΔ
    simp only [localParts, Option.some.injEq] at hΔ
    subst hΔ
    rw [hE] at hh
    obtain ⟨e', he', hk', ha', hlift⟩ := discInsE_lift (out := 𝐨𝐮𝐭) hid hcup hmul hins hidIns hprev hh
      (List.mem_singleton_self _) rfl (fun _ => rfl)
      (a := localPiece (Record.xAt Cat K r i) U' V') (by simp [partL, Disc.term, Term.sub]) (hokF _ _ hfam)
    obtain ⟨e0, he0, hp0, -, hk0⟩ := hroot e' he'
    have hc' : compressedSub (𝐜𝐃) Pth = some (flatten Cat r.program (F.term (𝐊))) :=
      compressedSub_flatten (FamDiscAt.sub hfam)
    obtain ⟨i', vb', hx⟩ := posAtL_flatten_sub _ _ _ _ _ _ _ hD ha'
    rw [hlift lD] at hx
    have hl0 : tLift 𝐨𝐮𝐭 ((Disc.local U' (some (.atom (localPiece (Record.xAt Cat K r i) U' V')))
        (.leg V' .nil)).term 𝐊) ((partL [Step.compL] o (.loc (leafCount (Record.xAt Cat K r i)))).1 ++
        (partL [Step.compL] o (.loc (leafCount (Record.xAt Cat K r i)))).2.2.1) lD = lD := by
      simp [partL, Disc.term, tLift]
    rw [hl0] at hx
    have hbase : compressedBase (𝐜𝐃) (e0.1 ++ e0.2.2.1) 0 =
        compressedBase (flatten Cat r.program (F.term (𝐊))) (e'.1 ++ e'.2.2.1) (compressedBase (𝐜𝐃) Pth 0) := by
      rw [hp0]; exact compressedBase_append_of _ _ _ _ _ hc'
    rw [← hbase] at hx
    simp only [flatten, localPiece] at hx
    rw [hlt]
    exact Record.entSim_loc hx (hmapOf he0 (by rw [hk0, hk']; rfl))
  · -- a seat of the construction
    intro iT vbT lT hT Pth Bi Bp σ E' hl iD vbD lD hD hlt
    have hc' := Record.dLinkBody_sub hl
    obtain ⟨b, hb, ⟨Pd, q, lam, Bpre, hfamB, -⟩, hh, hroot⟩ := hl
    have hokB : ∀ c ∈ (Bi.term 𝐊).parts, okA c := by
      intro c hc
      apply hokF _ _ hfamB c
      cases lam <;> simp [Disc.term, Term.parts, parts_body_append, hc]
    rw [hparts] at hb
    simp only [localParts, Option.some.injEq] at hb
    subst hb
    rw [hE] at hh
    obtain ⟨e', he', hk', ha', hlift⟩ := bodyInsE_lift (out := 𝐨𝐮𝐭) hid hcup hmul hins hidIns hprev hh
      (List.mem_singleton_self _) rfl (fun _ => rfl)
      (a := localPiece (Record.xAt Cat K r i) U' V') (by simp [partL, Body.term, Disc.term, Term.sub]) hokB
    obtain ⟨e0, he0, hp0, -, hk0⟩ := hroot e' he'
    have ha2 := append_sub_left Bi Bp _ _ ha'
    obtain ⟨i', vb', hx⟩ := posAtL_flatten_sub _ _ _ _ _ _ _ hD ha2
    rw [tLift_append hid hmul Bi Bp _ _ _ ha', hlift] at hx
    have hl0 : ∀ l, tLift 𝐨𝐮𝐭 ((Body.disc (Disc.local U' (some (.atom (localPiece (Record.xAt Cat K r i) U' V')))
        (.leg V' .nil)) .nil).term 𝐊) ((partL [Step.tens_l, Step.compL] o
        (.loc (leafCount (Record.xAt Cat K r i)))).1 ++ (partL [Step.tens_l, Step.compL] o
        (.loc (leafCount (Record.xAt Cat K r i)))).2.2.1) l = l := by
      intro l; simp [partL, Body.term, Disc.term, tLift, hid, permLift]
    rw [hl0] at hx
    have hbase : compressedBase (𝐜𝐃) (e0.1 ++ e0.2.2.1) 0 =
        compressedBase (flatten Cat r.program ((Bi.append Bp).term (𝐊))) (e'.1 ++ e'.2.2.1)
          (compressedBase (𝐜𝐃) Pth 0) := by
      rw [hp0]; exact compressedBase_append_of _ _ _ _ _ hc'
    rw [← hbase] at hx
    simp only [flatten, localPiece] at hx
    rw [hlt]
    exact Record.entSim_loc hx (hmapOf he0 (by rw [hk0, hk']; rfl))
  · -- a seat of the local tensor in the port
    intro iT vbT lT hT Pth t hl iD vbD lD hD hlt
    obtain ⟨ht, hkept, hroot⟩ := hl
    rw [hparts] at ht
    simp only [localParts, Option.some.injEq] at ht
    subst ht
    rw [hE] at hroot
    obtain ⟨e0, he0, hp0, -, hk0⟩ := hroot _ (List.mem_singleton_self _)
    have hbase : compressedBase (𝐜𝐃) (e0.1 ++ e0.2.2.1) 0 = compressedBase (𝐜𝐃) Pth 0 := by
      rw [hp0]; simp [partL]
    simp only [flatten, localPiece] at hD
    rw [← hbase] at hD
    rw [hlt]
    exact Record.entSim_loc hD (hmapOf he0 (by rw [hk0]; rfl))

end Loc

end SymPlGH.Paper.Section14Record
