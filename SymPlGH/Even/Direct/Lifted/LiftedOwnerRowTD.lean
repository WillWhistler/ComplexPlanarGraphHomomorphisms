module

public import SymPlGH.Even.Direct.Lifted.LiftedOwnerSlotsTD

/-!
# The target of an owner is its row, and its atom facts combine

Lemma 14.34, read at the lifts.

Two properties at the atoms of a recipe hold together at its atoms (`atAtomsL_and`), and a property at the atoms
gives what it implies at every atom (`atAtomsL_mono`). The letters of the target of a
recipe whose target segments are those of the ports of a row by key are the letters of the row
(`sideLetters_tgt_row`). At a read cap, members agreeing on the two halves of its legs agree on the halves of the list
of its members (`capMirror_of_getD`). An owner recipe is in order at its node at every lift at the typed datum
(`recipeNodeOKL_ownerTD`). The members of a read cap off the rails, threaded to its legs as its decorations,
agree on the two halves of its member list off its cuts (`capMirror_atom`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

local notation "Recipe" => SymPlGH.Record.Direct.Expr

section Atoms

variable {L : ExactFieldPresentation} {R₀ : RecordDatum L} {H : Type} [Group H]
  (outP : CExpr R₀.signature → H) (NT : NodeTables R₀.signature) (ws : WordProgram) (ra : ℕ → ℕ)
  (cutsAt : ℕ → List (ℕ × ℕ × ℕ × ℕ)) (segs : ℕ → List (ℕ × Bool × Bool × ℕ)) (cw cv : ℕ → List AccTerm)
  (F G : H → Recipe → ℕ → ℕ → List AccTerm → Prop)

/-- **Two properties at the atoms of a recipe hold together at its atoms.** -/
theorem atAtomsL_and : ∀ (ρ : H) (r : Recipe) (offW offV : ℕ) (ms : List AccTerm),
    AtAtomsL outP NT ws ra cutsAt segs cw cv F ρ r offW offV ms →
    AtAtomsL outP NT ws ra cutsAt segs cw cv G ρ r offW offV ms →
    AtAtomsL outP NT ws ra cutsAt segs cw cv (fun ρ r offW offV ms => F ρ r offW offV ms ∧ G ρ r offW offV ms)
      ρ r offW offV ms
  | ρ, .comp f g, offW, offV, ms, hF, hG =>
      ⟨atAtomsL_and ρ f offW offV ms hF.1 hG.1, atAtomsL_and ρ g _ _ _ hF.2 hG.2⟩
  | ρ, .tensor f g, offW, offV, _, hF, hG =>
      ⟨atAtomsL_and _ f offW offV _ hF.1 hG.1, atAtomsL_and ρ g _ _ _ hF.2 hG.2⟩
  | _, .coupon _ _ _, _, _, _, hF, hG => ⟨hF, hG⟩
  | _, .identity _, _, _, _, hF, hG => ⟨hF, hG⟩
  | _, .cup _, _, _, _, hF, hG => ⟨hF, hG⟩
  | _, .cap _, _, _, _, hF, hG => ⟨hF, hG⟩

/-- **A property at the atoms of a recipe gives every property it implies at every atom.** -/
theorem atAtomsL_mono (h : ∀ ρ r offW offV ms, (∀ f g, r ≠ .comp f g) → (∀ f g, r ≠ .tensor f g) →
      F ρ r offW offV ms → G ρ r offW offV ms) :
    ∀ (ρ : H) (r : Recipe) (offW offV : ℕ) (ms : List AccTerm),
      AtAtomsL outP NT ws ra cutsAt segs cw cv F ρ r offW offV ms →
      AtAtomsL outP NT ws ra cutsAt segs cw cv G ρ r offW offV ms
  | ρ, .comp f g, offW, offV, ms, hF => ⟨atAtomsL_mono h ρ f offW offV ms hF.1, atAtomsL_mono h ρ g _ _ _ hF.2⟩
  | ρ, .tensor f g, offW, offV, _, hF => ⟨atAtomsL_mono h _ f offW offV _ hF.1, atAtomsL_mono h ρ g _ _ _ hF.2⟩
  | ρ, .coupon _ _ _, offW, offV, ms, hF => h ρ _ offW offV ms (fun _ _ e => by cases e) (fun _ _ e => by cases e) hF
  | ρ, .identity _, offW, offV, ms, hF => h ρ _ offW offV ms (fun _ _ e => by cases e) (fun _ _ e => by cases e) hF
  | ρ, .cup _, offW, offV, ms, hF => h ρ _ offW offV ms (fun _ _ e => by cases e) (fun _ _ e => by cases e) hF
  | ρ, .cap _, offW, offV, ms, hF => h ρ _ offW offV ms (fun _ _ e => by cases e) (fun _ _ e => by cases e) hF

end Atoms

section Letters

variable {L : ExactFieldPresentation} {R₀ : RecordDatum L} (P : DecoProgram) (segs : ℕ → List (ℕ × Bool × Bool × ℕ))
  (X : CompressedExpansion R₀.signature) (ws : WordProgram) (ra : ℕ → ℕ)

/-- **The letters of the target of a recipe are the letters of a row** whose ports carry its target segments by key. -/
theorem sideLetters_tgt_row (hPW : ∀ a, (segDecoWord P (segs a)).map Prod.fst = ws.word a) (addr : ℕ → ℕ)
    (r : Recipe) (row : List (ℕ × Bool))
    (hkey : (r.segTgt segs ra).map segKey = (row.flatMap (portSegsAt segs addr)).map segKey) :
    sideLetters X ws (tgtPorts ra r) = (rowWord ws addr row).map X.letterOf := by
  have hkey' : ((tgtPorts ra r).flatMap (portSegsAt segs id)).map segKey =
      ((row.map (portAt addr)).flatMap (portSegsAt segs id)).map segKey := by
    rw [← segTgt_eq_flatMap, List.flatMap_map, hkey]
    congr 1
  rw [← letters_segDecoWord_ports P segs X ws hPW, segDecoWord_congr_key P hkey',
    letters_segDecoWord_ports P segs X ws hPW]
  simp only [sideLetters, rowWord, List.flatMap_map]

end Letters

section TD

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} [RT.PrincipalReaders] {H : Type} [Group H] [Fintype H]
  (T : LiftedLetters RT R₀.letters H) (lo : Letter → Fin R₀.letters) (tl : Letter → H → Letter)
  (loT : Letter → Fin RT.letters) {A : H → Matrix RT.Reg RT.Reg L.K} {act : H → RT.Perms → RT.Perms}
  {hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a}
  {τ : H → Equiv.Perm (Σ s, Fin (RT.slots s))} (hτ : SlotTwist T A act R₀.readerCount hreaders τ)
  (pv : ℕ → RT.Perms ⋊[actHom hτ.act hτ.mul] H) (D₀ : DecoReading R₀)
  (untyped : Fin RT.letters → Fin R₀.letters) (hcount : ∀ a, R₀.readerCount (untyped a) = RT.readerCount a)
  (P : DecoProgram) (κ : ℕ → H)
  (inProgram outP : CExpr R₀.signature → H) (X : CompressedExpansion R₀.signature)
  (ws : WordProgram) (letterCup : ∀ a : Letter, OExpr R₀.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
  (NT : NodeTables R₀.signature) (ra : ℕ → ℕ) (cutsAt : ℕ → List (ℕ × ℕ × ℕ × ℕ))
  (segs : ℕ → List (ℕ × Bool × Bool × ℕ)) (cw cv : ℕ → List AccTerm)
  (tabV : ℕ → ℕ → ℕ → List AccTerm → List AccTerm → Option (DecoSel R₀ AccTerm)) (rail : Letter → Bool)
  (carries : Fin R₀.signature.coupons → Bool)
  (TableOK : ℕ → ℕ → ℕ → List AccTerm → List AccTerm → Option (DecoSel R₀ AccTerm) → Prop)
  (wv : H → CExpr R₀.signature → DecoSel R₀ (RT.Perms ⋊[actHom hτ.act hτ.mul] H) → SelWord RT)

local notation "𝓡" => rdTD T lo tl loT hτ pv D₀ untyped hcount P κ

/-- **An owner recipe is in order at its node at every lift at the typed datum** (Lemmas 14.34 and 14.37):
its oracle reads it (`recipeOracleL_owner`) and fits it (`oracleFitsL_recipe_atoms`, `oracleFitsL_atom_td`), its words
and atoms hold, and its source is empty. -/
theorem recipeNodeOKL_ownerTD (hlt : ∀ x l, loT (tl x l) = T.lo l (lo x)) (hX : X.letterOf = lo)
    (hws : ∀ a, (P.word a).map Prod.fst = ws.word a)
    (hin : ∀ c, inProgram c = wordPerm T.σ (inLettersC X ws c)) (hout : ∀ c, outP c = wordPerm T.σ (outLettersC X ws c))
    (hw0 : ∀ lam J, wv lam J (.lit []) = [])
    (hwcup : ∀ lam q σ, wv lam (.cup q) σ = (𝓡).den P (cupCapLift outP lam (.cup q) : H) σ)
    (hwcap : ∀ lam q σ, wv lam (.cap q) σ = (𝓡).den P (cupCapLift outP lam (.cap q) : H) σ)
    (letter : ℕ × Bool → Fin R₀.letters) (endOf : ℕ → Bool) (e0 : ℕ) (addr : ℕ → ℕ) (row : List (ℕ × Bool))
    (pieces : List (StrandStart × (ℕ × ℕ × ℕ))) (recipe : Recipe) (x : NodeWG R₀.signature R₀)
    (hx1 : x.1 = withReads letter endOf e0 addr row pieces (recipeC NT ws ra cutsAt recipe))
    (hx2 : x.2.2.1 = passTurns NT ws ra cutsAt segs cw cv tabV rail recipe 0 0 [])
    (hsrc : recipe.segSrc segs ra = []) (hW : WordsOK NT ws ra cutsAt segs P X carries recipe)
    (hA : AtomsOK NT ws ra cutsAt segs cw cv tabV rail TableOK recipe 0 0 [])
    (hcr : RecipeCapsRead ws ra rail X letterCup recipe) (ρ : H)
    (leaf fr : ℕ → RT.Perms ⋊[actHom hτ.act hτ.mul] H)
    (htab : AtAtomsL outP NT ws ra cutsAt segs cw cv
      (TableFitL (mr := 𝓡) (X := X) (ws := ws) (letterCup := letterCup) (NT := NT) (ra := ra) (cw := cw) (tabV := tabV)
        (wv := wv) (ev := AccTerm.eval leaf fr)) ρ recipe 0 0 []) :
    RecipeNodeOKL outP X ws letterCup carries NT ra cutsAt segs cw cv P (nodeOL 𝓡 outP wv ρ leaf fr x)
      (TurnLettersL T inProgram outP X ws letterCup) tabV rail TableOK ρ recipe 0 0 [] := by
  have hl : ([] : List AccTerm).length = (recipe.segSrc segs ra).length := by rw [hsrc]; rfl
  refine ⟨?_, hW, hA, hl⟩
  exact oracleFitsL_recipe_atoms T inProgram outP X ws letterCup NT ra cutsAt segs cw cv tabV rail P carries TableOK wv
    (AccTerm.eval leaf fr) _ _
    (oracleFitsL_atom_td T lo tl loT hτ pv D₀ untyped hcount P κ inProgram outP X ws letterCup NT ra cutsAt segs cw cv
      tabV rail carries TableOK wv (AccTerm.eval leaf fr) _ hlt hX hws hin hout hw0 hwcup hwcap)
    ρ recipe 0 0 []
    (recipeOracleL_owner (T := T) (lo := lo) (tl := tl) (loT := loT) (hτ := hτ) (pv := pv) (D₀ := D₀)
      (untyped := untyped) (hcount := hcount) (P := P) (κ := κ) (NT := NT) (ws := ws) (ra := ra) (cutsAt := cutsAt)
      (segs := segs) (cw := cw) (cv := cv) (outP := outP) (tabV := tabV) (rail := rail) wv letter endOf e0 addr row
      pieces recipe x hx1 hx2 ρ leaf fr)
    hl hW hA hcr htab

end TD

/-- **Members agreeing on the two legs of a read cap agree on the two halves of its member list.** -/
theorem capMirror_of_getD {M : Type} (ev : AccTerm → M) (ms : List AccTerm) (n i : ℕ) (hi : i < n)
    (h : ev (ms.getD (n - 1 - i) .one) = ev (ms.getD (n + i) .one)) :
    ev ((ms.take n).getD (n - 1 - i) .one) = ev ((ms.drop n).getD i .one) := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt (by omega),
    List.getElem?_drop, ← List.getD_eq_getElem?_getD, ← List.getD_eq_getElem?_getD]
  exact h


section Caps

variable {L : ExactFieldPresentation} {R₀ : RecordDatum L} (NT : NodeTables R₀.signature) (ws : WordProgram)
  (ra : ℕ → ℕ) (cutsAt : ℕ → List (ℕ × ℕ × ℕ × ℕ)) (segs : ℕ → List (ℕ × Bool × Bool × ℕ)) (P : DecoProgram)
  (X : CompressedExpansion R₀.signature) (carries : Fin R₀.signature.coupons → Bool)

/-- **The letters of a segment of a read cap, read against its direction, are letters of its word.** -/
theorem mem_word_of_capSeg (hws : ∀ a, (P.word a).map Prod.fst = ws.word a) {w : ℕ}
    (hW : WordsOK NT ws ra cutsAt segs P X carries (.cap w)) {i : ℕ} (hi : i < (segs (ra w)).length) {x : Letter}
    (hx : x ∈ portWordAt ws (((segs (ra w)).getD i (0, false, false, 0)).1,
      !((segs (ra w)).getD i (0, false, false, 0)).2.1)) :
    x ∈ ws.word (ra w) := by
  obtain ⟨hWw, -⟩ := hW
  rw [← map_fst_decoWordAt ws P hws] at hx
  obtain ⟨u, hu', rfl⟩ := List.mem_map.mp hx
  show u.1 ∈ ws.word (ra w)
  rw [← hws, ← hWw]
  refine List.mem_map_of_mem (List.mem_flatten.mpr ⟨_, List.mem_map_of_mem
    (a := (segs (ra w)).getD i (0, false, false, 0)) ?_, hu'⟩)
  rw [List.getD_eq_getElem _ _ hi]
  exact List.getElem_mem hi

/-- **The members of a read cap off the rails agree on the two halves of its member list off its cuts** (Lemma 14.34):
the members threaded to its legs are the decorations of its segments and of their duals, which agree off the cuts. -/
theorem capMirror_atom (hws : ∀ a, (P.word a).map Prod.fst = ws.word a) {w : ℕ}
    (hW : WordsOK NT ws ra cutsAt segs P X carries (.cap w)) (rail : Letter → Bool)
    (hoff : ∀ x ∈ ws.word (ra w), rail x = false) (mem : ℕ × Bool × Bool × ℕ → AccTerm) (ms : List AccTerm)
    {M : Type} [Group M] (leaf fr : ℕ → M)
    (hth : ∀ i < (segs (ra w)).length,
      (∀ x ∈ portWordAt ws (((segs (ra w)).getD i (0, false, false, 0)).1,
        !((segs (ra w)).getD i (0, false, false, 0)).2.1), rail x = false) →
      (ms.getD ((segs (ra w)).length + i) .one).eval leaf fr =
          (mem ((segs (ra w)).getD i (0, false, false, 0))).eval leaf fr ∧
        (i ∉ (cutsAt w).map Prod.fst → (ms.getD ((segs (ra w)).length - 1 - i) .one).eval leaf fr =
          (mem (((segs (ra w)).getD i (0, false, false, 0)).1, !((segs (ra w)).getD i (0, false, false, 0)).2.1,
            !((segs (ra w)).getD i (0, false, false, 0)).2.2.1, ((segs (ra w)).getD i (0, false, false, 0)).2.2.2)).eval
              leaf fr))
    (hdu : ∀ i < (segs (ra w)).length, i ∉ (cutsAt w).map Prod.fst →
      (∀ x ∈ portWordAt ws (((segs (ra w)).getD i (0, false, false, 0)).1,
        !((segs (ra w)).getD i (0, false, false, 0)).2.1), rail x = false) →
      (mem (((segs (ra w)).getD i (0, false, false, 0)).1, !((segs (ra w)).getD i (0, false, false, 0)).2.1,
          !((segs (ra w)).getD i (0, false, false, 0)).2.2.1, ((segs (ra w)).getD i (0, false, false, 0)).2.2.2)).eval
          leaf fr =
        (mem ((segs (ra w)).getD i (0, false, false, 0))).eval leaf fr) :
    ∀ i < (segs (ra w)).length, i ∉ (cutsAt w).map Prod.fst →
      AccTerm.eval leaf fr ((ms.take (segs (ra w)).length).getD ((segs (ra w)).length - 1 - i) .one) =
        AccTerm.eval leaf fr ((ms.drop (segs (ra w)).length).getD i .one) := by
  intro i hi hcut
  have hr : ∀ x ∈ portWordAt ws (((segs (ra w)).getD i (0, false, false, 0)).1,
      !((segs (ra w)).getD i (0, false, false, 0)).2.1), rail x = false :=
    fun x hx => hoff x (mem_word_of_capSeg NT ws ra cutsAt segs P X carries hws hW hi hx)
  obtain ⟨h1, h2⟩ := hth i hi hr
  refine capMirror_of_getD (AccTerm.eval leaf fr) ms _ i hi ?_
  rw [h2 hcut, h1]
  exact hdu i hi hcut hr

end Caps

end SymPlGH.Record.Direct
