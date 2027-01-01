module

public import SymPlGH.Even.Direct.Lifted.LiftedOwnerRecipeTD
public import SymPlGH.Even.Direct.Lifted.LiftedEntryTyped
public import SymPlGH.Even.Direct.Lifted.LiftedElimCarriedTD
public import SymPlGH.Even.Direct.TD.TDReturnsDual

/-!
# The carried positions of an owner recipe hold the slots of their letters at the typed datum

Lemmas 14.34 and 14.37, read at the lifts.

The carried positions of a recipe with the lifts of their letters are its carried positions but the returns of its
circles (`map_fst_passCarriedLL`), and depend on the lifts of the ports only at their forward ends
(`passCarriedLL_congr_pl`). At the typed datum, a position carried in global slots holds the slot of its letter at
`tdCl` (`tdCarried_slot`), which is the slot at the lift of its letter when the entry is typed (`slotLinks_tdCl`); the
entries of a recipe whose sides are typed are typed (`passCarriedLL_typed`). So the carried positions of an owner hold
the slots of their letters at the lifts (`carriedSlotsYL_of_carried`).

The other facts of an owner at the typed datum: its oracle reads its recipe (`recipeOracleL_owner`), its tuple reaches
past the variables of its recipe (`nVars_recipe_le`), its source is empty (`src_empty_td`), and its row read port by
port is its ports read word by word (`rowDenL_splitRuns_td`), so its target read word by word is its row
(`sideDenL_tgt_row_td`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

local notation "Recipe" => SymPlGH.Record.Direct.Expr

section CarriedL

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} [RT.PrincipalReaders] {H : Type} [Group H]
  (NT : NodeTables R₀.signature) (ws : WordProgram) (ra : ℕ → ℕ) (cutsAt : ℕ → List (ℕ × ℕ × ℕ × ℕ))
  (segs : ℕ → List (ℕ × Bool × Bool × ℕ)) (cw cv : ℕ → List AccTerm)
  (mr : MemberReading R₀ RT) (P : DecoProgram) (outP : CExpr R₀.signature → H) (pl : H → ℕ × Bool → mr.Lift)

/-- **The carried positions of a recipe at the lifts depend on the lifts of the ports at their forward ends only.** -/
theorem passCarriedLL_congr_pl (pl' : H → ℕ × Bool → mr.Lift) (hpl : ∀ lam a, pl lam (a, false) = pl' lam (a, false)) :
    ∀ (ρ : H) (r : Recipe) (offW offV : ℕ) (ms : List AccTerm),
      passCarriedLL NT ws ra cutsAt segs cw cv mr P outP pl ρ r offW offV ms =
        passCarriedLL NT ws ra cutsAt segs cw cv mr P outP pl' ρ r offW offV ms
  | ρ, .coupon l s t, offW, offV, ms => by simp only [passCarriedLL, hpl]
  | _, .identity _, _, _, _ => rfl
  | _, .cup _, _, _, _ => rfl
  | ρ, .cap w, _, offV, ms => by simp only [passCarriedLL, hpl]
  | ρ, .comp f g, offW, offV, ms => by
      simp only [passCarriedLL, passCarriedLL_congr_pl pl' hpl ρ f, passCarriedLL_congr_pl pl' hpl ρ g]
  | ρ, .tensor f g, offW, offV, ms => by
      simp only [passCarriedLL, passCarriedLL_congr_pl pl' hpl _ f, passCarriedLL_congr_pl pl' hpl ρ g]

end CarriedL

section TD

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} [RT.PrincipalReaders] {H : Type} [Group H] [Fintype H]
  (T : LiftedLetters RT R₀.letters H) (lo : Letter → Fin R₀.letters) (tl : Letter → H → Letter)
  (loT : Letter → Fin RT.letters) {A : H → Matrix RT.Reg RT.Reg L.K} {act : H → RT.Perms → RT.Perms}
  {hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a}
  {τ : H → Equiv.Perm (Σ s, Fin (RT.slots s))} (hτ : SlotTwist T A act R₀.readerCount hreaders τ)
  (pv : ℕ → RT.Perms ⋊[actHom hτ.act hτ.mul] H) (D₀ : DecoReading R₀)
  (untyped : Fin RT.letters → Fin R₀.letters) (hcount : ∀ a, R₀.readerCount (untyped a) = RT.readerCount a)
  (P : DecoProgram) (κ : ℕ → H) (st : ℕ × ℕ → H × Fin R₀.letters) {d : ℕ}
  (NT : NodeTables R₀.signature) (ws : WordProgram) (ra : ℕ → ℕ) (cutsAt : ℕ → List (ℕ × ℕ × ℕ × ℕ))
  (segs : ℕ → List (ℕ × Bool × Bool × ℕ)) (cw cv : ℕ → List AccTerm) (outP : CExpr R₀.signature → H)
  (pl : H → ℕ × Bool → H)
  (tabV : ℕ → ℕ → ℕ → List AccTerm → List AccTerm → Option (DecoSel R₀ AccTerm)) (rail : Letter → Bool)
  (X : CompressedExpansion R₀.signature) (carries : Fin R₀.signature.coupons → Bool)
  (TableOK : ℕ → ℕ → ℕ → List AccTerm → List AccTerm → Option (DecoSel R₀ AccTerm) → Prop)

local notation "𝓡" => rdTD T lo tl loT hτ pv D₀ untyped hcount P κ
local notation "𝓅𝓁" => fun (lam : H) (q : ℕ × Bool) => (permLift (outP (CExpr.identity q)) lam : H)

/-- **The carried positions of an owner recipe hold the slots of their letters at the lifts at the typed datum**
(Lemmas 14.34 and 14.37): every carried position but the returns is carried in global slots at the
node, and the sides of the atoms of the recipe are typed from lifts agreeing with the left lifts of the ports at their
forward ends. -/
theorem carriedSlotsYL_of_carried (I : TDInputs T lo tl loT hτ pv D₀ untyped P κ st)
    (hpl : ∀ lam a, pl lam (a, false) = permLift (outP (.identity (a, false))) lam)
    (ev : AccTerm → RT.Perms ⋊[actHom hτ.act hτ.mul] H) (y : List (Fin d)) (ρ : H) (c : CExpr R₀.signature)
    (r : Recipe) (hW : WordsOK NT ws ra cutsAt segs P X carries r)
    (hA : AtomsOK NT ws ra cutsAt segs cw cv tabV rail TableOK r 0 0 [])
    (hl : ([] : List AccTerm).length = (r.segSrc segs ra).length)
    (hside : SidesTypedLL T lo tl loT hτ pv D₀ untyped hcount P κ st NT ws ra cutsAt segs cw cv outP pl ev ρ r 0 0 [])
    (hC : ∀ e ∈ passCarriedR NT ws ra cutsAt segs cw cv P r 0 0 [],
      VarCarriedL (d := d) outP (SlotAtTD T lo hτ pv D₀ P st d) ρ c y e.2.1 e.2.2 (ev e.1)) :
    CarriedSlotsYL NT ws ra cutsAt segs cw cv 𝓡 P outP 𝓅𝓁 ev y ρ r 0 0 [] := by
  intro p hp
  rw [← passCarriedLL_congr_pl NT ws ra cutsAt segs cw cv 𝓡 P outP pl 𝓅𝓁 hpl] at hp
  have hty := passCarriedLL_typed T lo tl loT hτ pv D₀ untyped hcount P κ st NT ws ra cutsAt segs cw cv outP pl tabV
    rail X carries TableOK ev ρ r 0 0 [] hW hA hl hside p hp
  have hfst : p.1 ∈ passCarriedR NT ws ra cutsAt segs cw cv P r 0 0 [] := by
    rw [← map_fst_passCarriedLL NT ws ra cutsAt segs cw cv 𝓡 P outP pl ρ]
    exact List.mem_map_of_mem hp
  obtain ⟨k, l, -, -, a₀, v', _l₀, -, hv, hT⟩ := hC p.1 hfst
  obtain ⟨t', ht', hs⟩ := tdCarried_slot T lo tl loT hτ pv D₀ untyped hcount P κ st I hT
  have hlink := slotLinks_tdCl T lo tl loT hτ pv D₀ untyped hcount P κ st I ev
    [(p : (AccTerm × (ℕ × ℕ × Bool) × ℕ) × H)]
    (fun q hq => by rcases List.mem_singleton.mp hq with rfl; exact hty) p List.mem_cons_self t' ht'
  refine ⟨t', ht', ?_⟩
  rw [hv, ← hlink, ← hs]
  rfl

/-- **The row of an owner read port by port is its ports read word by word** at the typed datum, when the left lift of
every port of the row is the left lift of its addressed port. -/
theorem rowDenL_splitRuns_td (addr : ℕ → ℕ) (plR : H → ℕ × Bool → H)
    (hpl : ∀ lam q, plR lam q = permLift (outP (.identity (portAt addr q))) lam)
    (ev : AccTerm → RT.Perms ⋊[actHom hτ.act hτ.mul] H) (ρ : H) :
    ∀ (row : List (ℕ × Bool)) (ms : List AccTerm),
      rowDenL 𝓡 P outP addr plR (fun e => segPairs (segs (addr e))) ρ row (splitRuns (portSegsAt segs addr) row ms)
          ev =
        sideDenL 𝓡 P outP 𝓅𝓁 segs ρ (row.map (portAt addr)) ms ev
  | [], _ => rfl
  | q :: row, ms => by
      have hrow : ∀ row : List (ℕ × Bool), rowPermL outP id (row.map (portAt addr)) = rowPermL outP addr row := by
        intro row
        induction row with
        | nil => rfl
        | cons q' row ih => simp only [List.map_cons, rowPermL, ih, portPermL, portAt, id]
      have hps : portSegsAt segs id (portAt addr q) = portSegsAt segs addr q := rfl
      simp only [splitRuns, rowDenL, List.map_cons, sideDenL]
      rw [rowDenL_splitRuns_td addr plR hpl ev ρ row, hrow, hps, hpl, runSel_eq_segSel]

/-- **The target of an owner recipe read word by word is its row read port by port** at the typed datum (Lemma 14.34),
when the target segments of the recipe are those of the ports of the row by key. -/
theorem sideDenL_tgt_row_td (hout : ∀ c, outP c = wordPerm T.σ (outLettersC X ws c)) (hX : X.letterOf = lo)
    (hPW : ∀ a, (segDecoWord P (segs a)).map Prod.fst = ws.word a) (addr : ℕ → ℕ) (plR : H → ℕ × Bool → H)
    (hpl : ∀ lam q, plR lam q = permLift (outP (.identity (portAt addr q))) lam)
    (ev : AccTerm → RT.Perms ⋊[actHom hτ.act hτ.mul] H) (ρ : H) (r : Recipe) (row : List (ℕ × Bool))
    (ms : List AccTerm)
    (hkey : (r.segTgt segs ra).map segKey = (row.flatMap (portSegsAt segs addr)).map segKey)
    (hlen : ms.length = (row.flatMap (portSegsAt segs addr)).length) :
    sideDenL 𝓡 P outP 𝓅𝓁 segs ρ (tgtPorts ra r) ms ev =
      rowDenL 𝓡 P outP addr plR (fun e => segPairs (segs (addr e))) ρ row (splitRuns (portSegsAt segs addr) row ms)
        ev := by
  rw [rowDenL_splitRuns_td T lo tl loT hτ pv D₀ untyped hcount P κ segs outP addr plR hpl ev ρ]
  have hkey' : ((tgtPorts ra r).flatMap (portSegsAt segs id)).map segKey =
      ((row.map (portAt addr)).flatMap (portSegsAt segs id)).map segKey := by
    rw [← segTgt_eq_flatMap, List.flatMap_map, hkey]
    congr 1
  have hl2 : ((row.map (portAt addr)).flatMap (portSegsAt segs id)).length = ms.length := by
    rw [hlen, List.flatMap_map]
    congr 1
  have hl1 : ((tgtPorts ra r).flatMap (portSegsAt segs id)).length = ms.length := by
    have h := congrArg List.length hkey'
    simp only [List.length_map] at h
    rw [h, hl2]
  have hlet : sideLetters X ws (tgtPorts ra r) = sideLetters X ws (row.map (portAt addr)) := by
    rw [← letters_segDecoWord_ports P segs X ws hPW, ← letters_segDecoWord_ports P segs X ws hPW,
      segDecoWord_congr_key P hkey']
  rw [sideDenL_rdTD T lo tl loT hτ pv D₀ untyped hcount P κ outP X ws segs ev hout hX hPW ρ _ _ hl1,
    sideDenL_rdTD T lo tl loT hτ pv D₀ untyped hcount P κ outP X ws segs ev hout hX hPW ρ _ _ hl2,
    rowPermL_wordPerm T.σ outP X ws id hout, rowPermL_wordPerm T.σ outP X ws id hout, segSel_congr_key hkey']
  congr 3

/-- **The oracle of an owner reads its recipe**: the oracle values of the node at the word nodes of its recipe are the
turns of the recipe read by the readers of their lifts (`RecipeOracleL`), the reads of the node after them. -/
theorem recipeOracleL_owner (wv : H → CExpr R₀.signature → DecoSel R₀ (RT.Perms ⋊[actHom hτ.act hτ.mul] H) → SelWord RT)
    (letter : ℕ × Bool → Fin R₀.letters) (endOf : ℕ → Bool) (e0 : ℕ) (addr : ℕ → ℕ) (row : List (ℕ × Bool))
    (pieces : List (StrandStart × (ℕ × ℕ × ℕ))) (recipe : Recipe) (x : NodeWG R₀.signature R₀)
    (hx1 : x.1 = withReads letter endOf e0 addr row pieces (recipeC NT ws ra cutsAt recipe))
    (hx2 : x.2.2.1 = passTurns NT ws ra cutsAt segs cw cv tabV rail recipe 0 0 []) (ρ : H)
    (leaf fr : ℕ → RT.Perms ⋊[actHom hτ.act hτ.mul] H) :
    RecipeOracleL outP ws NT ra cutsAt segs cw cv tabV rail wv (AccTerm.eval leaf fr) (nodeOL 𝓡 outP wv ρ leaf fr x) ρ
      recipe 0 0 [] := by
  intro k _ hk
  obtain ⟨c, mss, tu, car⟩ := x
  simp only at hx1 hx2
  subst hx1 hx2
  show wordLiftAtL outP wv ρ _ k _ = _
  rw [Nat.sub_zero, wordLiftAtL_withReads outP wv letter endOf e0 addr row ρ pieces _ k (by omega)]
  rfl

/-- **The tuple of an owner reaches past the variables of its recipe** when it reads the variables of the node. -/
theorem nVars_recipe_le (letter : ℕ × Bool → Fin R₀.letters) (endOf : ℕ → Bool) (e0 : ℕ) (addr : ℕ → ℕ)
    (row : List (ℕ × Bool)) (pieces : List (StrandStart × (ℕ × ℕ × ℕ))) (recipe : Recipe) (y : List (Fin d))
    (hy : y.length = nVars (withReads letter endOf e0 addr row pieces (recipeC NT ws ra cutsAt recipe))) :
    0 + nVars (recipeC NT ws ra cutsAt recipe) ≤ y.length := by
  have := nVars_le_withReads letter endOf e0 addr row pieces (recipeC NT ws ra cutsAt recipe)
  omega

/-- **An owner recipe from the empty word has no source letters and reads an empty source.** -/
theorem src_empty_td (hPW : ∀ a, (segDecoWord P (segs a)).map Prod.fst = ws.word a) (r : Recipe)
    (hsrc : r.segSrc segs ra = []) (ev : AccTerm → RT.Perms ⋊[actHom hτ.act hτ.mul] H) (ρ : H) :
    sideLetters X ws (srcPorts ra r) = [] ∧ sideDenL 𝓡 P outP 𝓅𝓁 segs ρ (srcPorts ra r) [] ev = [] := by
  have hf : (srcPorts ra r).flatMap (portSegsAt segs id) = [] := by rw [← segSrc_eq_flatMap, hsrc]
  refine ⟨?_, ?_⟩
  · rw [← letters_segDecoWord_ports P segs X ws hPW, hf]
    rfl
  · apply List.eq_nil_of_length_eq_zero
    rw [length_sideDenL 𝓡 P outP 𝓅𝓁 segs ev ρ _ [] (by rw [hf]; rfl), hf]
    rfl

end TD

end SymPlGH.Record.Direct
