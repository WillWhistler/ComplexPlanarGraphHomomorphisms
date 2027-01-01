module

public import SymPlGH.Paper.Section14PlusDiscCupChain
public import SymPlGH.Paper.Section14PlusDiscNodeChildExact
public import SymPlGH.Paper.Section14DiscAtomShapes

/-!
# The letters of the cups of the blocks placed at a node, in the final disc (Section 14.10, Lemma 14.47)

The cups of the blocks `X₁, …, X_k` of a string placed at the position `n` of the front of a disc (`Disc.insertCups`)
carry their letter entries (`insCupsEL`). Each entry of a cup stays one entry through the cups placed later
(`insEnt` moves it to `Disc.insT`), and the cup keeps its shape (`PlacedCup`): the letter `t` of the block `j` stands at
the places `n + s_j + t` and `n + 2 |X| - 1 - (s_j + t)` of the front after the blocks, `s_j` the letters of the blocks
before it, moved by the map `σ` of the later cups (`DiscInsE.cupEnt`, `insCupsEL_cupPlaced`). In the written-out final
disc, both places are reached from the leaf of the nested cup of the letter with the move `1`
(`Record.placedCups_chain`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

section Entries

variable {W A : Type} {K : Kinds W A} {π : Type} {isDisc : π → Bool} {splitAt : ℕ → π → Option (π × π)}
  {cutAt : ℕ → ℕ → π → Option (π × π)}

/-- An entry neither read as a whole disc nor split as an identity goes to the moved path. -/
theorem insEnt_of_plain (d : Disc W A) (n : ℕ) (X : List W) (e : List Step × List W × (List Step × ℕ × π))
    (hk : isDisc e.2.2.2.2 = false) (hs : ∀ m, splitAt m e.2.2.2.2 = none) :
    insEnt K isDisc splitAt cutAt d n X e = [(d.insT K n X (e.1 ++ e.2.2.1), e.2.1, ([], e.2.2.2))] := by
  simp only [insEnt, hk, Bool.false_eq_true, ↓reduceIte]
  split
  · simp [hs]
  · rfl

/-- **The entry of a placed cup through the cups placed later**: it stays one entry, at the moved path, and the cup
keeps its shape there, its places moved by the map of the later cups. -/
theorem DiscInsE.cupEnt {d F : Disc W A} {E E' : List (List Step × List W × (List Step × ℕ × π))} {σ : ℕ → ℕ}
    (hi : DiscInsE K isDisc splitAt cutAt d E F E' σ) (hv : d.Valid K) {p q : List Step} {w : List W} {o : ℕ}
    {k : π} (he : (p, w, q, o, k) ∈ E) (hk : isDisc k = false) (hs : ∀ m, splitAt m k = none) {g : ℕ → ℕ}
    (hc : PlacedCup K d w (p ++ q) g) :
    ∃ p' q', (p', w, q', o, k) ∈ E' ∧ PlacedCup K F w (p' ++ q') (σ ∘ g) := by
  induction hi with
  | refl => exact ⟨p, q, he, hc⟩
  | cup n X k0 hh hp hn _ ih =>
    rename_i F0 E0 E0' σ0 _
    obtain ⟨p', q', hm, hc'⟩ := ih he
    have hvF := hh.toAt.valid hv
    refine ⟨Disc.insT K F0 n X (p' ++ q'), [], ?_, ?_⟩
    · refine List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨_, hm, ?_⟩)
      rw [insEnt_of_plain F0 n X _ hk hs]
      exact List.mem_singleton_self _
    · rw [List.append_nil]
      exact PlacedCup.insertCup F0 n X hc' hvF hp hn

theorem blocks_sum_take_add_getD_le : ∀ (Xs : List (List W)) (j : ℕ), j < Xs.length →
    ((Xs.take j).map List.length).sum + (Xs.getD j []).length ≤ Xs.flatten.length
  | [], _, h => by simp at h
  | X :: Xs, 0, _ => by simp
  | X :: Xs, j + 1, h => by
    have := blocks_sum_take_add_getD_le Xs j (by simpa using h)
    simp only [List.take_succ_cons, List.map_cons, List.sum_cons, List.getD_cons_succ, List.flatten_cons,
      List.length_append]
    omega

/-- **The cups of the blocks placed at the position `n`**: the entry of the cup of the block `j` (with the leaf and kind
`kf j`) is an entry of `insCupsEL`, and the cup stands there with the letter `t` of the block at the places
`n + s_j + t` and `n + 2 |X| - 1 - (s_j + t)` of the front, `s_j` the letters of the blocks before it. -/
theorem insCupsEL_cupPlaced : ∀ (Xs : List (List W)) (d : Disc W A) (n : ℕ) (kf : ℕ → List Step × ℕ × π)
    (Ea : List (List Step × List W × (List Step × ℕ × π))),
    d.Valid K → d.Placeable K n → n ≤ (Disc.front K d).length → (∀ X ∈ Xs, ∀ w ∈ X, ¬ K.colour w) →
    (∀ j, (kf j).1 = [] ∧ isDisc (kf j).2.2 = false ∧ ∀ m, splitAt m (kf j).2.2 = none) →
    ∀ j < Xs.length, ∃ p q g, (p, Xs.getD j [], q, (kf j).2.1, (kf j).2.2) ∈
        insCupsEL K isDisc splitAt cutAt d n Xs kf Ea ∧
      PlacedCup K (d.insertCups K n Xs) (Xs.getD j []) (p ++ q) g ∧
      ∀ t < (Xs.getD j []).length, g t = n + ((Xs.take j).map List.length).sum + t ∧
        g (2 * (Xs.getD j []).length - 1 - t) =
          n + 2 * Xs.flatten.length - 1 - (((Xs.take j).map List.length).sum + t)
  | [], _, _, _, _, _, _, _, _, _, j, hj => by simp at hj
  | X :: Xs, d, n, kf, Ea, hv, hp, hn, hX, hkf, j, hj => by
    obtain ⟨hp', hn'⟩ := Disc.placeable_mid d n X hv hn hp
    have hv' := Disc.valid_insertCup d n X (hX X List.mem_cons_self) hv hp
    have hX' : ∀ Y ∈ Xs, ∀ w ∈ Y, ¬ K.colour w := fun Y hY => hX Y (List.mem_cons_of_mem _ hY)
    cases j with
    | zero =>
      have hE := DiscInsE.insCupsShift (K := K) (isDisc := isDisc) (splitAt := splitAt) (cutAt := cutAt) Xs
        (fun j => kf (j + 1)) (.refl (d.insertCup K n X) (insEL K isDisc splitAt cutAt d n X (kf 0) Ea))
        hv' hp' hn' hX'
      have hmem : (d.insNew K n X, X, (kf 0).1, (kf 0).2.1, (kf 0).2.2) ∈
          insEL K isDisc splitAt cutAt d n X (kf 0) Ea := List.mem_cons_self
      have hc : PlacedCup K (d.insertCup K n X) X (d.insNew K n X ++ (kf 0).1) (fun u => n + u) := by
        rw [(hkf 0).1, List.append_nil]
        exact PlacedCup.insertCup_new d n X hv hp hn
      obtain ⟨p, q, hm, hc'⟩ := hE.cupEnt hv' hmem (hkf 0).2.1 (hkf 0).2.2 hc
      refine ⟨p, q, _, hm, hc', fun t ht => ?_⟩
      simp only [List.getD_cons_zero] at ht
      simp only [List.getD_cons_zero, List.take_zero, List.map_nil, List.sum_nil, Function.comp_apply, id,
        insShift, List.flatten_cons, List.length_append]
      constructor <;> split_ifs <;> omega
    | succ j =>
      obtain ⟨p, q, g, hm, hc, hg⟩ := insCupsEL_cupPlaced Xs (d.insertCup K n X) (n + X.length)
        (fun j => kf (j + 1)) (insEL K isDisc splitAt cutAt d n X (kf 0) Ea) hv' hp' hn' hX'
        (fun j => hkf (j + 1)) j (by simpa using hj)
      have hb := blocks_sum_take_add_getD_le Xs j (by simpa using hj)
      refine ⟨p, q, g, hm, hc, fun t ht => ?_⟩
      simp only [List.getD_cons_succ] at ht ⊢
      obtain ⟨h1, h2⟩ := hg t ht
      simp only [List.take_succ_cons, List.map_cons, List.sum_cons, List.flatten_cons, List.length_append]
      constructor <;> omega

end Entries

end SymPlGH.Paper.Section14Composite

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Paper.Section14Composite

variable {P : PlusData} {Cat : PlusCatalogue P} {ws : WordProgram}

set_option quotPrecheck false
set_option hygiene false

local notation "𝐖" => Cat.plusProgram ws
local notation "𝐊" => plusKinds Cat ws
local notation "𝐅" => flatten Cat ws

/-- A composite of identities, cups, caps and crossings has no occurrences. -/
theorem blocksOf_false_occFree {c : CExpr P.R.signature} (h : BlocksOf (fun _ => False) c) :
    OccFree c = true := by
  induction h with
  | identity | cup | cap | table => rfl
  | block h => exact h.elim
  | comp _ _ ihf ihg | tensor _ _ ihf ihg => simp [OccFree, ihf, ihg]

/-- **The pairings of a composite of parts of the expansion have no occurrences**, where its parts have their
shapes. -/
theorem pairsFree_of_atomShapes {t : Term Letter (Section14Composite.Piece P)} (h : Section14Composite.AtomShapes Cat ws t) :
    PairsFree t := by
  intro a ha hk
  obtain ⟨o', ho⟩ := (mem_atomsAt_iff Cat ws t 0 a).mpr ha
  exact blocksOf_false_occFree ((h.1 _ ho).2.1 (by rw [hk]; decide))

theorem PairsFree.of_sub : ∀ {t t' : Term Letter (Section14Composite.Piece P)} {p : List Step},
    PairsFree t → t.sub p = some t' → PairsFree t'
  | t, t', [], h, hs => by
      simp only [Term.sub, Option.some.injEq] at hs; subst hs; exact h
  | .comp f g, t', Step.compL :: p, h, hs => PairsFree.of_sub (PairsFree.comp h).1 hs
  | .comp f g, t', Step.compR :: p, h, hs => PairsFree.of_sub (PairsFree.comp h).2 hs
  | .tensor f g, t', Step.tens_l :: p, h, hs => PairsFree.of_sub (PairsFree.tensor h).1 hs
  | .tensor f g, t', Step.tens_r :: p, h, hs => PairsFree.of_sub (PairsFree.tensor h).2 hs
  | .atom _, _, _ :: _, _, hs => by simp [Term.sub] at hs
  | .ident _, _, _ :: _, _, hs => by simp [Term.sub] at hs
  | .comp _ _, _, Step.tens_l :: _, _, hs => by simp [Term.sub] at hs
  | .comp _ _, _, Step.tens_r :: _, _, hs => by simp [Term.sub] at hs
  | .tensor _ _, _, Step.compL :: _, _, hs => by simp [Term.sub] at hs
  | .tensor _ _, _, Step.compR :: _, _, hs => by simp [Term.sub] at hs

/-- The pairings of a disc of the family have no occurrences where those of the root have none. -/
theorem PairsFree.famDiscAt {Δ F : Disc Letter (Section14Composite.Piece P)} {p : List Step}
    (h : PairsFree (Δ.term (𝐊))) (hF : FamDiscAt Δ p F) : PairsFree (F.term (𝐊)) :=
  h.of_sub hF.sub

variable {RT : RecordDatum P.L} {H : Type} [Group H]
  {T : LiftedLetters RT P.R.letters H} {d : ℕ} {code : RT.Perms ↪ Fin d} {act : H → RT.Perms → RT.Perms}
  {inProgram outP : CExpr P.R.signature → H} {X : CompressedExpansion P.R.signature}
  {passes : ℕ → ℕ × Bool → ℕ × Bool → ℕ → Prop} {ρ : H} {c : CExpr P.R.signature} {y : List (Fin d)}

local notation "𝐰" => WireMove T code act inProgram outP X (𝐖) passes ρ c y
local notation "𝐛" => WireBands T code act inProgram outP X (𝐖) passes ρ c y

/-- **The letters of the cups of the blocks placed at a node reach the final front with the move `1`.** The cups of
the blocks `Xs` placed at the position `n` of the front of the disc `da`, followed by cups placed later (the history
`hi` from `da.insertCups n Xs` to `F`, map `σ`): the entry of the cup of the block `j` is an entry of `F` at a path
`p ++ q`, and in the written-out term of `F` read from the leaf `o`, the letter `t` of the block, at the places
`σ (n + s_j + t)` and `σ (n + 2 |X| - 1 - (s_j + t))` of the target (`s_j` the letters of the blocks before it), is
reached from the leaf `compressedBase … (p ++ q) o + 2 t` of its nested cup by chains with the move `1`. -/
theorem Record.placedCups_chain (hact : ∀ t, act t 1 = 1)
    {da F : Disc Letter (Section14Composite.Piece P)} {n : ℕ} {Xs : List Word}
    {kf : ℕ → List Step × ℕ × LetterPart} {Ea E E' : List LetterEntry} {σ : ℕ → ℕ}
    (hv : da.Valid (𝐊)) (hp : da.Placeable (𝐊) n) (hn : n ≤ (Disc.front (𝐊) da).length)
    (hX : ∀ Y ∈ Xs, ∀ w ∈ Y, ¬ (𝐊).colour w)
    (hkf : ∀ j, (kf j).1 = [] ∧ isDiscL (kf j).2.2 = false ∧ ∀ m, splitAtL m (kf j).2.2 = none)
    (hsub : ∀ e ∈ insCupsEL (𝐊) isDiscL splitAtL cutAtL da n Xs kf Ea, e ∈ E)
    (hi : DiscInsE (𝐊) isDiscL splitAtL cutAtL (da.insertCups (𝐊) n Xs) E F E' σ)
    (hdF : PartsDen Cat ws (F.term (𝐊))) (hpF : PairsFree (F.term (𝐊)))
    {l : H} {o vb : ℕ} (hw : 𝐛 l (𝐅 (F.term (𝐊))) o vb) :
    ∀ j < Xs.length, ∃ p q, (p, Xs.getD j [], q, (kf j).2.1, (kf j).2.2) ∈ E' ∧
      ∀ t < (Xs.getD j []).length,
        (∃ z, ((runTgt (𝐖) (𝐅 (F.term (𝐊))) o)[σ (n + ((Xs.take j).map List.length).sum + t)]?).map
            Prod.fst = some z ∧ 𝐰 (compressedBase (𝐅 (F.term (𝐊))) (p ++ q) o + 2 * t, 0) z 1) ∧
        (∃ z, ((runTgt (𝐖) (𝐅 (F.term (𝐊))) o)[σ (n + 2 * Xs.flatten.length - 1 -
            (((Xs.take j).map List.length).sum + t))]?).map Prod.fst = some z ∧
          𝐰 (compressedBase (𝐅 (F.term (𝐊))) (p ++ q) o + 2 * t, 0) z 1) := by
  intro j hj
  have hvi := Disc.valid_insertCups da n Xs hX hv hn hp
  obtain ⟨p0, q0, g0, hm0, hc0, hg0⟩ := insCupsEL_cupPlaced Xs da n kf Ea hv hp hn hX hkf j hj
  obtain ⟨p, q, hm, hc⟩ := hi.cupEnt hvi (hsub _ hm0) (hkf j).2.1 (hkf j).2.2 hc0
  have hvF := hi.toAt.valid hvi
  refine ⟨p, q, hm, fun t ht => ⟨?_, ?_⟩⟩
  · obtain ⟨z, hz, hmv⟩ := PlacedCup.chain hact hc hvF hdF hpF hw t (by omega)
    refine ⟨z, ?_, ?_⟩
    · rw [← List.getElem?_map]
      simpa only [Function.comp_apply, (hg0 t ht).1] using hz
    · simpa only [placedCupIdx, ht, ↓reduceIte] using hmv
  · obtain ⟨z, hz, hmv⟩ := PlacedCup.chain hact hc hvF hdF hpF hw (2 * (Xs.getD j []).length - 1 - t)
      (by omega)
    refine ⟨z, ?_, ?_⟩
    · rw [← List.getElem?_map]
      simpa only [Function.comp_apply, (hg0 t ht).2] using hz
    · have e : placedCupIdx (Xs.getD j []).length (2 * (Xs.getD j []).length - 1 - t) = t := by
        simp only [placedCupIdx]; split_ifs <;> omega
      rwa [e] at hmv

end SymPlGH.Paper.Section14Record
