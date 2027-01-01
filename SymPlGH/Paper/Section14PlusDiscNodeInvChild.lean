module

public import SymPlGH.Paper.Section14PlusDiscNodeInv
public import SymPlGH.Paper.Section14PlusDiscLetterMoveRoute

/-!
# The discs of the children at their places in the disc of the root (Section 14.10, Lemma 14.47)

A disc with its entries after cups placed later (`DiscInsE`) carries every disc of its family along with its entries: a
cup goes down into the disc or misses it (`FamDiscAt.route_or_miss`), so the disc of a child with the cups that reach
it, and its entries moved with them, stands at a path of the disc after the cups, its entries under that path
(`DiscInsE.project`). Entries are compared through their full paths (`UnderE`).
-/

@[expose] public section

set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

section Generic

variable {W A : Type} {K : Kinds W A} {π : Type} {isDisc : π → Bool} {splitAt : ℕ → π → Option (π × π)}
  {cutAt : ℕ → ℕ → π → Option (π × π)}

/-- **An entry stands under the path `p` in a list of entries**: an entry of the list has the full path `p` followed by
the full path of the entry, the same string, leaf and kind. -/
def UnderE (p : List Step) (e : List Step × List W × (List Step × ℕ × π))
    (E : List (List Step × List W × (List Step × ℕ × π))) : Prop :=
  ∃ e0 ∈ E, e0.1 ++ e0.2.2.1 = p ++ (e.1 ++ e.2.2.1) ∧ e0.2.1 = e.2.1 ∧ e0.2.2.2 = e.2.2.2

theorem underE_of_mem {e : List Step × List W × (List Step × ℕ × π)} {E : List (List Step × List W × (List Step × ℕ × π))}
    (h : e ∈ E) : UnderE [] e E := ⟨e, h, rfl, rfl, rfl⟩

theorem underE_pref {p : List Step} {e : List Step × List W × (List Step × ℕ × π)}
    {E : List (List Step × List W × (List Step × ℕ × π))} (h : (p ++ e.1, e.2) ∈ E) : UnderE p e E :=
  ⟨_, h, by simp, rfl, rfl⟩

theorem UnderE.trans {p q : List Step} {e : List Step × List W × (List Step × ℕ × π)}
    {E E' : List (List Step × List W × (List Step × ℕ × π))} (h : UnderE q e E)
    (h' : ∀ e' ∈ E, UnderE p e' E') : UnderE (p ++ q) e E' := by
  obtain ⟨e0, he0, h1, h2, h3⟩ := h
  obtain ⟨e1, he1, k1, k2, k3⟩ := h' e0 he0
  exact ⟨e1, he1, by rw [k1, h1, List.append_assoc], k2.trans h2, k3.trans h3⟩

theorem normE_of_underE {p : List Step} {e e0 : List Step × List W × (List Step × ℕ × π)}
    (h1 : e0.1 ++ e0.2.2.1 = p ++ (e.1 ++ e.2.2.1)) (h2 : e0.2.1 = e.2.1) (h3 : e0.2.2.2 = e.2.2.2) :
    normE e0 = (p ++ (normE e).1, (normE e).2) := by
  simp only [normE, h1, h2, h3]

mutual
theorem FamDiscAt.trans' : ∀ {G : Disc W A} {p : List Step} {F : Disc W A}, FamDiscAt G p F →
    ∀ {q : List Step} {F' : Disc W A}, FamDiscAt F q F' → FamDiscAt G (p ++ q) F'
  | _, _, _, .self, _, _, h => h
  | _, _, _, .body h, _, _, h' => .body (FamDiscAtB.trans' h h')
  | _, _, _, .bodyL h, _, _, h' => .bodyL (FamDiscAtB.trans' h h')
  | _, _, _, .wrap h, _, _, h' => .wrap (FamDiscAt.trans' h h')
  | _, _, _, .pairing h, _, _, h' => .pairing (FamDiscAt.trans' h h')
  | _, _, _, .bendFront h, _, _, h' => .bendFront (FamDiscAt.trans' h h')

theorem FamDiscAtB.trans' : ∀ {b : Body W A} {p : List Step} {F : Disc W A}, FamDiscAtB b p F →
    ∀ {q : List Step} {F' : Disc W A}, FamDiscAt F q F' → FamDiscAtB b (p ++ q) F'
  | _, _, _, .disc h, _, _, h' => .disc (FamDiscAt.trans' h h')
  | _, _, _, .discR h, _, _, h' => .discR (FamDiscAtB.trans' h h')
  | _, _, _, .legR h, _, _, h' => .legR (FamDiscAtB.trans' h h')
end

/-- **Histories compose.** -/
theorem DiscInsE.trans {d F G : Disc W A} {E E' E'' : List (List Step × List W × (List Step × ℕ × π))}
    {σ τ : ℕ → ℕ} (h : DiscInsE K isDisc splitAt cutAt d E F E' σ) (h' : DiscInsE K isDisc splitAt cutAt F E' G E'' τ) :
    DiscInsE K isDisc splitAt cutAt d E G E'' (τ ∘ σ) := by
  induction h' with
  | refl => exact h
  | cup n X k _ hp hn hX ih => exact .cup n X k (ih h) hp hn hX

/-- **The disc of the family carried along a history**: from a history of a valid disc `G0` with its entries, a disc `F0`
of its family at `p0` with entries under `p0` has a history of its own, to a disc standing at a path of the disc at the
end, its entries under that path. -/
theorem DiscInsE.project {G0 : Disc W A} {E0 : List (List Step × List W × (List Step × ℕ × π))}
    (hv : G0.Valid K) {p0 : List Step} {F0 : Disc W A}
    {Ea0 : List (List Step × List W × (List Step × ℕ × π))} (hF0 : FamDiscAt G0 p0 F0)
    (hE0 : ∀ e ∈ Ea0, UnderE p0 e E0) : ∀ {G : Disc W A} {E : List (List Step × List W × (List Step × ℕ × π))}
    {σ : ℕ → ℕ}, DiscInsE K isDisc splitAt cutAt G0 E0 G E σ →
    G.Valid K ∧ ∃ p F Ea τ, FamDiscAt G p F ∧ DiscInsE K isDisc splitAt cutAt F0 Ea0 F Ea τ ∧
      ∀ e ∈ Ea, UnderE p e E
  | _, _, _, .refl _ _ => ⟨hv, p0, F0, Ea0, id, hF0, .refl _ _, hE0⟩
  | _, _, _, .cup (F := F') (E' := E') n X k hprev hp hn hX => by
      obtain ⟨hvF, p, F, Ea, τ, hFG, hhist, hunder⟩ := DiscInsE.project hv hF0 hE0 hprev
      refine ⟨Disc.valid_insertCup F' n X hX hvF hp, ?_⟩
      rcases hFG.route_or_miss n X with ⟨m, hr⟩ | hm
      · obtain ⟨hpF, hmF, -⟩ := hr.placeable hvF hp hn
        refine ⟨p, F.insertCup K m X, insEL K isDisc splitAt cutAt F m X k Ea, _, hr.famDiscAt X,
          .cup m X k hhist hpF hmF hX, ?_⟩
        intro e he
        simp only [insEL, List.mem_cons, List.mem_flatMap] at he
        rcases he with rfl | ⟨e1, he1, he⟩
        · refine ⟨(F'.insNew K n X, X, k), List.mem_cons_self, ?_, rfl, rfl⟩
          simp [hr.insNew X]
        · obtain ⟨e0, he0, h1, h2, h3⟩ := hunder e1 he1
          have hE : insEnt K isDisc splitAt cutAt F' n X e0 =
              prefG p (insEnt K isDisc splitAt cutAt F m X e1) := by
            rw [← insEnt_normE, normE_of_underE h1 h2 h3, insEnt_route hr X, insEnt_normE]
          refine ⟨(p ++ e.1, e.2), ?_, by simp, rfl, rfl⟩
          simp only [insEL, List.mem_cons, List.mem_flatMap]
          exact Or.inr ⟨e0, he0, by rw [hE]; exact List.mem_map.mpr ⟨e, he, rfl⟩⟩
      · refine ⟨Disc.insT K F' n X p, F, Ea, τ, hm.2.2.2, hhist, ?_⟩
        intro e he
        obtain ⟨e0, he0, h1, h2, h3⟩ := hunder e he
        have hE : insEnt K isDisc splitAt cutAt F' n X e0 =
            [(Disc.insT K F' n X p ++ (e.1 ++ e.2.2.1), e.2.1, ([], e.2.2.2))] := by
          rw [← insEnt_normE, normE_of_underE h1 h2 h3]
          simpa [normE] using insEnt_miss (isDisc := isDisc) (splitAt := splitAt) (cutAt := cutAt) hm (normE e)
        refine ⟨(Disc.insT K F' n X p ++ (e.1 ++ e.2.2.1), e.2.1, ([], e.2.2.2)), ?_, by simp, rfl, rfl⟩
        simp only [insEL, List.mem_cons, List.mem_flatMap]
        exact Or.inr ⟨e0, he0, by rw [hE]; exact List.mem_singleton_self _⟩

/-- **The cups of the blocks of a string placed one after the other** extend a history, the entries moved by
`insCupsEL`. -/
theorem DiscInsE.insCups {d0 : Disc W A} {E0 : List (List Step × List W × (List Step × ℕ × π))} :
    ∀ (Xs : List (List W)) {d : Disc W A} {n : ℕ} (kf : ℕ → List Step × ℕ × π)
      {Ea : List (List Step × List W × (List Step × ℕ × π))} {σ : ℕ → ℕ},
      DiscInsE K isDisc splitAt cutAt d0 E0 d Ea σ → d.Valid K → d.Placeable K n → n ≤ (Disc.front K d).length →
      (∀ X ∈ Xs, ∀ w ∈ X, ¬ K.colour w) →
      ∃ τ, DiscInsE K isDisc splitAt cutAt d0 E0 (d.insertCups K n Xs) (insCupsEL K isDisc splitAt cutAt d n Xs kf Ea) τ
  | [], _, _, _, _, σ, h, _, _, _, _ => ⟨σ, h⟩
  | X :: Xs, d, n, kf, Ea, σ, h, hv, hp, hn, hX => by
      obtain ⟨hp', hn'⟩ := Disc.placeable_mid d n X hv hn hp
      simp only [Disc.insertCups, insCupsEL]
      exact DiscInsE.insCups Xs (fun j => kf (j + 1)) (.cup n X (kf 0) h hp hn (hX X List.mem_cons_self))
        (Disc.valid_insertCup d n X (hX X List.mem_cons_self) hv hp) hp' hn'
        (fun Y hY => hX Y (List.mem_cons_of_mem _ hY))

end Generic

end SymPlGH.Paper.Section14Composite

/-! ## The children of the nodes -/

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.Evaluation.Odd.Record SymPlGH.NativeOwner
open SymPlGH.Paper.Section14Composite SymPlGH.Paper.Decorations

variable {P : PlusData} (Cat : PlusCatalogue P) (K : RecordKit) (r : Record)
  (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature) (cands : Bool → List Letter) (ext : ExtLetterEs)
  (Δr : Disc Letter (Section14Composite.Piece P))

set_option quotPrecheck false
set_option hygiene false

local notation "𝐊" => plusKinds Cat r.program
local notation "𝐄" => (Record.letterEs' Cat K r leg cands ext r.rootNode 0).1

variable {Cat K r leg cands ext Δr}

/-- **A disc of the family of the disc of a node, with entries under its path, stands at its place in the disc of the
root**, with its own history. -/
theorem Record.dLink_child_of {i o : ℕ} {Pth : List Step} {F : Disc Letter (Section14Composite.Piece P)} {σ : ℕ → ℕ}
    {E' : List LetterEntry} (hlink : Record.DLinkDisc Cat K r leg cands ext Δr i o Pth F σ E')
    {Δi : Disc Letter (Section14Composite.Piece P)} (hΔi : (Record.partsAt' Cat leg cands K r i).disc = some Δi) (hvi : Δi.Valid (𝐊))
    {a oa : ℕ} {p0 : List Step} {Δa : Disc Letter (Section14Composite.Piece P)}
    (hΔa : (Record.partsAt' Cat leg cands K r a).disc = some Δa) (hfam : FamDiscAt Δi p0 Δa)
    (hmem : ∀ e ∈ (Record.letterEs' Cat K r leg cands ext a oa).1,
      UnderE p0 e (Record.letterEs' Cat K r leg cands ext i o).1) :
    ∃ p Fa τ Ea, Record.DLinkDisc Cat K r leg cands ext Δr a oa (Pth ++ p) Fa τ Ea := by
  obtain ⟨Δ, hΔ, hF, hh, hroot⟩ := hlink
  rw [hΔi, Option.some.injEq] at hΔ; subst hΔ
  obtain ⟨-, p, Fa, Ea, τ, hFa, hha, hund⟩ := DiscInsE.project hvi hfam hmem hh
  exact ⟨p, Fa, τ, Ea, Δa, hΔa, FamDiscAt.trans' hF hFa, hha, fun e he => UnderE.trans (hund e he) hroot⟩

/-- **A disc with a history of its own up to the disc of a node**, its entries at the end among those of the node,
stands at its place in the disc of the root. -/
theorem Record.dLink_child_of_hist {i o : ℕ} {Pth : List Step} {F : Disc Letter (Section14Composite.Piece P)} {σ : ℕ → ℕ}
    {E' : List LetterEntry} (hlink : Record.DLinkDisc Cat K r leg cands ext Δr i o Pth F σ E')
    {Δi : Disc Letter (Section14Composite.Piece P)} (hΔi : (Record.partsAt' Cat leg cands K r i).disc = some Δi) (hvi : Δi.Valid (𝐊))
    {a oa : ℕ} {Δa : Disc Letter (Section14Composite.Piece P)} (hΔa : (Record.partsAt' Cat leg cands K r a).disc = some Δa)
    {Ea1 : List LetterEntry} {σ1 : ℕ → ℕ}
    (hh1 : DiscInsE (𝐊) isDiscL splitAtL cutAtL Δa (Record.letterEs' Cat K r leg cands ext a oa).1 Δi Ea1 σ1)
    (hmem : ∀ e ∈ Ea1, e ∈ (Record.letterEs' Cat K r leg cands ext i o).1) :
    ∃ p Fa τ Ea, Record.DLinkDisc Cat K r leg cands ext Δr a oa (Pth ++ p) Fa τ Ea := by
  obtain ⟨Δ, hΔ, hF, hh, hroot⟩ := hlink
  rw [hΔi, Option.some.injEq] at hΔ; subst hΔ
  obtain ⟨-, p, Fa, Ea, τ, hFa, hha, hund⟩ :=
    DiscInsE.project hvi .self (fun e he => underE_of_mem (hmem e he)) hh
  exact ⟨p, Fa, τ ∘ σ1, Ea, Δa, hΔa, FamDiscAt.trans' hF hFa, hh1.trans hha,
    fun e he => UnderE.trans (hund e he) hroot⟩

/-- **The children of a juxtaposition stand at their places in the disc of the root.** -/
theorem Record.dLink_child_juxt {i o a b : ℕ} (he : r.exprs[i]? = some (.juxt a b)) {Pth : List Step}
    {F : Disc Letter (Section14Composite.Piece P)} {σ : ℕ → ℕ} {E' : List LetterEntry}
    (hlink : Record.DLinkDisc Cat K r leg cands ext Δr i o Pth F σ E')
    (hv : ∀ Δ, (Record.partsAt' Cat leg cands K r i).disc = some Δ → Δ.Valid (𝐊)) :
    (∃ p Fa τ Ea, Record.DLinkDisc Cat K r leg cands ext Δr a (Record.childOff Cat K r i [Step.tens_l] o)
      (Pth ++ p) Fa τ Ea) ∧
    (∃ p Fb τ Eb, Record.DLinkDisc Cat K r leg cands ext Δr b (Record.childOff Cat K r i [Step.tens_r] o)
      (Pth ++ p) Fb τ Eb) := by
  obtain ⟨hi, he'⟩ := List.getElem?_eq_some_iff.mp he
  obtain ⟨Δi, hΔi, -⟩ := id hlink
  have hP := partsAt'_eq_env Cat leg cands K r i hi
  rw [he', nodePartsWith_of_ne _ _ _ _ _ _ _ _ _ _ (by intro _ _ _ _ h; cases h)] at hP
  have hΔi' := hΔi
  rw [hP] at hΔi'
  simp only [nodeParts, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hΔi'
  obtain ⟨da, hda, db, hdb, hΔ⟩ := hΔi'
  obtain ⟨ha, hda'⟩ := envParts'_disc Cat leg cands K r hda
  obtain ⟨hb, hdb'⟩ := envParts'_disc Cat leg cands K r hdb
  subst hΔ
  have hL : (Record.letterEs' Cat K r leg cands ext i o).1 =
      prefL [Step.tens_l] (Record.letterEs' Cat K r leg cands ext a (Record.childOff Cat K r i [Step.tens_l] o)).1 ++
        prefL [Step.tens_r, Step.tens_l]
          (Record.letterEs' Cat K r leg cands ext b (Record.childOff Cat K r i [Step.tens_r] o)).1 := by
    rw [Record.letterEs', dite_eq_left_of_eq_true (eq_true hi)]
    simp [he', ha, hb]
  refine ⟨Record.dLink_child_of hlink hΔi (hv _ hΔi) hda' (.body (.disc .self)) fun e he => ?_,
    Record.dLink_child_of hlink hΔi (hv _ hΔi) hdb' (.body (.discR (.disc .self))) fun e he => ?_⟩
  · rw [hL]; exact underE_pref (List.mem_append_left _ (List.mem_map.mpr ⟨e, he, rfl⟩))
  · rw [hL]; exact underE_pref (List.mem_append_right _ (List.mem_map.mpr ⟨e, he, rfl⟩))

/-- **The children of a tensor of maps stand at their places in the disc of the root.** -/
theorem Record.dLink_child_mtensor {i o a b : ℕ} (he : r.exprs[i]? = some (.mtensor a b)) {Pth : List Step}
    {F : Disc Letter (Section14Composite.Piece P)} {σ : ℕ → ℕ} {E' : List LetterEntry}
    (hlink : Record.DLinkDisc Cat K r leg cands ext Δr i o Pth F σ E')
    (hv : ∀ Δ, (Record.partsAt' Cat leg cands K r i).disc = some Δ → Δ.Valid (𝐊)) :
    (∃ p Fa τ Ea, Record.DLinkDisc Cat K r leg cands ext Δr a (Record.childOff Cat K r i [Step.tens_l] o)
      (Pth ++ p) Fa τ Ea) ∧
    (∃ p Fb τ Eb, Record.DLinkDisc Cat K r leg cands ext Δr b (Record.childOff Cat K r i [Step.tens_r] o)
      (Pth ++ p) Fb τ Eb) := by
  obtain ⟨hi, he'⟩ := List.getElem?_eq_some_iff.mp he
  obtain ⟨Δi, hΔi, -⟩ := id hlink
  have hP := partsAt'_eq_env Cat leg cands K r i hi
  rw [he', nodePartsWith_of_ne _ _ _ _ _ _ _ _ _ _ (by intro _ _ _ _ h; cases h)] at hP
  have hΔi' := hΔi
  rw [hP] at hΔi'
  simp only [nodeParts, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hΔi'
  obtain ⟨da, hda, db, hdb, hΔ⟩ := hΔi'
  obtain ⟨ha, hda'⟩ := envParts'_disc Cat leg cands K r hda
  obtain ⟨hb, hdb'⟩ := envParts'_disc Cat leg cands K r hdb
  subst hΔ
  have hL : (Record.letterEs' Cat K r leg cands ext i o).1 =
      prefL [Step.tens_l] (Record.letterEs' Cat K r leg cands ext a (Record.childOff Cat K r i [Step.tens_l] o)).1 ++
        prefL [Step.tens_r, Step.tens_l]
          (Record.letterEs' Cat K r leg cands ext b (Record.childOff Cat K r i [Step.tens_r] o)).1 := by
    rw [Record.letterEs', dite_eq_left_of_eq_true (eq_true hi)]
    simp [he', ha, hb]
  refine ⟨Record.dLink_child_of hlink hΔi (hv _ hΔi) hda' (.body (.disc .self)) fun e he => ?_,
    Record.dLink_child_of hlink hΔi (hv _ hΔi) hdb' (.body (.discR (.disc .self))) fun e he => ?_⟩
  · rw [hL]; exact underE_pref (List.mem_append_left _ (List.mem_map.mpr ⟨e, he, rfl⟩))
  · rw [hL]; exact underE_pref (List.mem_append_right _ (List.mem_map.mpr ⟨e, he, rfl⟩))

/-- **The child of a scalar multiple** has the disc and the entries of the node. -/
theorem Record.dLink_child_scalar {i o c a : ℕ} (he : r.exprs[i]? = some (.scalar c a)) {Pth : List Step}
    {F : Disc Letter (Section14Composite.Piece P)} {σ : ℕ → ℕ} {E' : List LetterEntry}
    (hlink : Record.DLinkDisc Cat K r leg cands ext Δr i o Pth F σ E') :
    Record.DLinkDisc Cat K r leg cands ext Δr a (Record.childOff Cat K r i [] o) Pth F σ E' := by
  obtain ⟨hi, he'⟩ := List.getElem?_eq_some_iff.mp he
  obtain ⟨Δi, hΔi, hF, hh, hroot⟩ := hlink
  have hP := partsAt'_eq_env Cat leg cands K r i hi
  rw [he', nodePartsWith_of_ne _ _ _ _ _ _ _ _ _ _ (by intro _ _ _ _ h; cases h)] at hP
  rw [hP] at hΔi
  simp only [nodeParts] at hΔi
  obtain ⟨ha, hda⟩ := envParts'_disc Cat leg cands K r hΔi
  have hL : Record.letterEs' Cat K r leg cands ext i o =
      Record.letterEs' Cat K r leg cands ext a (Record.childOff Cat K r i [] o) := by
    rw [Record.letterEs', dite_eq_left_of_eq_true (eq_true hi)]
    simp [he', ha]
  rw [hL] at hh
  exact ⟨Δi, hda, hF, hh, hroot⟩

/-- **The child of a bend stands at its place in the disc of the root.** -/
theorem Record.dLink_child_bend {i o a k : ℕ} (he : r.exprs[i]? = some (.bend a k)) {Pth : List Step}
    {F : Disc Letter (Section14Composite.Piece P)} {σ : ℕ → ℕ} {E' : List LetterEntry}
    (hlink : Record.DLinkDisc Cat K r leg cands ext Δr i o Pth F σ E')
    (hv : ∀ Δ, (Record.partsAt' Cat leg cands K r i).disc = some Δ → Δ.Valid (𝐊)) :
    ∃ p Fa τ Ea, Record.DLinkDisc Cat K r leg cands ext Δr a
      (Record.childOff Cat K r i [Step.compR, Step.tens_r] o) (Pth ++ p) Fa τ Ea := by
  obtain ⟨hi, he'⟩ := List.getElem?_eq_some_iff.mp he
  obtain ⟨Δi, hΔi, -⟩ := id hlink
  have hP := partsAt'_eq_env Cat leg cands K r i hi
  rw [he', nodePartsWith_of_ne _ _ _ _ _ _ _ _ _ _ (by intro _ _ _ _ h; cases h)] at hP
  have hΔi' := hΔi
  rw [hP] at hΔi'
  simp only [nodeParts] at hΔi'
  rcases hA : (Record.envParts' Cat leg cands K r i a).disc with _ | da <;>
    rcases hC : (r.exprLegs K a).bind (fun la => splitItems r.program k la.1) with _ | c <;>
    simp only [hA, hC, discParts, Option.some.injEq, reduceCtorEq] at hΔi'
  obtain ⟨ha, hda'⟩ := envParts'_disc Cat leg cands K r hA
  subst hΔi'
  refine Record.dLink_child_of hlink hΔi (hv _ hΔi) hda' (.bodyL (.legR (.disc .self))) fun e he => ?_
  refine underE_pref ?_
  rw [Record.letterEs', dite_eq_left_of_eq_true (eq_true hi)]
  simp only [he', ha, dite_true]
  split
  · simp only [prefL, List.mem_cons, List.mem_map]
    exact Or.inr (Or.inr (Or.inr ⟨e, he, rfl⟩))
  · simp only [prefL, List.mem_map]
    exact ⟨e, he, rfl⟩

/-- **The child of a composite kept as the disc of its first node** stands at its place in the disc of the root. -/
theorem Record.dLink_child_mcomp_keep {i o a b : ℕ} (he : r.exprs[i]? = some (.mcomp a b)) {Pth : List Step}
    {F : Disc Letter (Section14Composite.Piece P)} {σ : ℕ → ℕ} {E' : List LetterEntry}
    (hlink : Record.DLinkDisc Cat K r leg cands ext Δr i o Pth F σ E')
    (hv : ∀ Δ, (Record.partsAt' Cat leg cands K r i).disc = some Δ → Δ.Valid (𝐊)) (ha : a < i) (hb : b < i)
    {Δa : Disc Letter (Section14Composite.Piece P)} {t : Term Letter (Section14Composite.Piece P)} {T : List Item}
    (hA : (Record.partsAt' Cat leg cands K r a).disc = some Δa) (hB : (Record.partsAt' Cat leg cands K r b).port = some t)
    (hT : (r.exprLegs K b).map Prod.snd = some T) (hc : t.atoms = 0 ∧ GapsOK Cat r.program Δa T) :
    ∃ p Fa τ Ea, Record.DLinkDisc Cat K r leg cands ext Δr a (Record.childOff Cat K r i [Step.compL] o)
      (Pth ++ p) Fa τ Ea := by
  obtain ⟨hi, he'⟩ := List.getElem?_eq_some_iff.mp he
  have hA' : (Record.envParts' Cat leg cands K r i a).disc = some Δa := by simp [Record.envParts', ha, hA]
  have hB' : (Record.envParts' Cat leg cands K r i b).port = some t := by simp [Record.envParts', hb, hB]
  have hΔ : (Record.partsAt' Cat leg cands K r i).disc = some Δa := by
    rw [partsAt'_eq_env Cat leg cands K r i hi, he',
      nodePartsWith_of_ne _ _ _ _ _ _ _ _ _ _ (by intro _ _ _ _ h; cases h)]
    simp [nodeParts, regroupParts, hA', hB', hT, hc, discParts]
  refine Record.dLink_child_of hlink hΔ (hv _ hΔ) hA .self fun e he => underE_of_mem ?_
  rw [Record.letterEs', dite_eq_left_of_eq_true (eq_true hi)]
  simp only [he', ha, dite_true, hA', hB', hT, hc, and_self, ite_true, List.mem_cons]
  exact Or.inr he

/-- **The child of a cup placed in a front stands at its place in the disc of the root**, where its disc is valid and the
cups of the blocks go at an allowed place of its front. -/
theorem Record.dLink_child_placeCup {i o p a n : ℕ} (he : r.exprs[i]? = some (.placeCup p a n)) {Pth : List Step}
    {F : Disc Letter (Section14Composite.Piece P)} {σ : ℕ → ℕ} {E' : List LetterEntry}
    (hlink : Record.DLinkDisc Cat K r leg cands ext Δr i o Pth F σ E')
    (hv : ∀ Δ, (Record.partsAt' Cat leg cands K r i).disc = some Δ → Δ.Valid (𝐊))
    (hpl : ∀ c da, (r.exprLegs K a).bind (fun la => splitItems r.program n la.2) = some c →
      (Record.partsAt' Cat leg cands K r a).disc = some da →
      da.Valid (𝐊) ∧ da.Placeable (𝐊) (discLetters Cat r.program c.1).length ∧
        (discLetters Cat r.program c.1).length ≤ (Disc.front (𝐊) da).length ∧
        ∀ X ∈ cupBlocks Cat r.program p (Record.gapPlan Cat K r), ∀ w ∈ X, ¬ (𝐊).colour w) :
    ∃ q Fa τ Ea, Record.DLinkDisc Cat K r leg cands ext Δr a (Record.childOff Cat K r i [Step.compL] o)
      (Pth ++ q) Fa τ Ea := by
  obtain ⟨hi, he'⟩ := List.getElem?_eq_some_iff.mp he
  obtain ⟨Δi, hΔi, -⟩ := id hlink
  have hP := partsAt'_eq_env Cat leg cands K r i hi
  rw [he', nodePartsWith_of_ne _ _ _ _ _ _ _ _ _ _ (by intro _ _ _ _ h; cases h)] at hP
  have hΔi' := hΔi
  rw [hP] at hΔi'
  simp only [nodeParts] at hΔi'
  rcases hC : (r.exprLegs K a).bind (fun la => splitItems r.program n la.2) with _ | c <;>
    simp only [hC, reduceCtorEq] at hΔi'
  rcases hA : (Record.envParts' Cat leg cands K r i a).disc with _ | da <;>
    simp only [hA, Option.map_none, Option.map_some, reduceCtorEq, Option.some.injEq] at hΔi'
  obtain ⟨ha, hda'⟩ := envParts'_disc Cat leg cands K r hA
  subst hΔi'
  obtain ⟨hva, hpa, hna, hX⟩ := hpl c da hC hda'
  obtain ⟨τ1, hh1⟩ := DiscInsE.insCups (isDisc := isDiscL) (splitAt := splitAtL) (cutAt := cutAtL)
    (cupBlocks Cat r.program p (Record.gapPlan Cat K r))
    (fun j => ([], Record.childOff Cat K r i [Step.compR, Step.tens_r, Step.tens_l] o,
      .cup ((cupBlocks Cat r.program p (Record.gapPlan Cat K r)).getD j []).length
        (((cupBlocks Cat r.program p (Record.gapPlan Cat K r)).take j).map List.length).sum))
    (.refl da (Record.letterEs' Cat K r leg cands ext a (Record.childOff Cat K r i [Step.compL] o)).1) hva hpa hna hX
  refine Record.dLink_child_of_hist hlink hΔi (hv _ hΔi) hda' hh1 fun e he => ?_
  rw [Record.letterEs', dite_eq_left_of_eq_true (eq_true hi)]
  simp only [he', ha, dite_true, hC, hA, List.mem_cons]
  exact Or.inr (Or.inr he)

end SymPlGH.Paper.Section14Record
