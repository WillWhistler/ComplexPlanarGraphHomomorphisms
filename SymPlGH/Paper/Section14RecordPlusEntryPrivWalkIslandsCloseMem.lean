module

public import SymPlGH.Paper.Section14RecordPlusEntryProbeMembers
public import SymPlGH.Paper.Section14RecordPlusEntryClosureNatural
public import SymPlGH.Even.Direct.Route.RouteExtraKeys

/-!
# The closures of the orthonormal charts of the bank currents in `D⁺` are bank members (Section 14.10)

A coupon of `D⁺` with the words and the entries of the closure of the orthonormal chart of a bank current, from the dual
current to the two rails of its shore, is a bank member (`plusCloseChart_mem`): its entry at the rails `[z, x]` and the
dual current at `t` is the conjugate coordinate of the current at `(x, z)` (`routeClosureChart_entry`), a nonzero
multiple of the compression of two straight wires of the shore.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Even.Record
  SymPlGH.TwoSorted SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Typed SymPlGH.Evaluation.Odd.Record
  SymPlGH.TwoSorted.MarkedRectangularOperator SymPlGH.NativeOwner FieldReaderCycle
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Decision.Even.Exist (SeedCat)
open scoped BigOperators Matrix Kronecker

section Route

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  (R : RouteTyping) (ex : List PlusKey)
  {plN : ∀ n ∈ (routeKeyData X R).names,
    PortPlacement (localExt D.residuePalette period (routeLetters X).ι) (Fin ((routeTable X R).alphabet.dim n))}

/-- **The closure of the orthonormal chart of a bank current in `D⁺` is a bank member**: a coupon with its words and entries. -/
theorem plusCloseChart_mem (hplaced : ∀ n hn, (plN n hn).PlacedAs (routeNameFine X R n) (routeNameCur X R n)
      (routeNameEmbed X R n)) (s : Bool) (M : TableBank DL DR s) (k : Fin (plusCore X R ex).coupons)
    (hwk : (plusCore X R ex).couponWords k = ([((routeLetters X).bankN s M, true)],
      [((routeTable X R).L.strand s, true), ((routeTable X R).L.strand s, false)]))
    (htk : (plusCore X R ex).couponTable k = (routeTable X R).alphabet.coupon
      ((routeTable X R).islandLabel (.cl ((routeTable X R).L.strand s) 0
        (EvenTableInputs.labelNumber
          (.chart s M : TableLabel (TableBank DL DR) (NormalState D period) (SeedCat D period)))))
      [((routeLetters X).bankN s M, true)]
      [((routeTable X R).L.strand s, true), ((routeTable X R).L.strand s, false)]) :
    (plusCore X R ex).CouponMem D.residuePalette (routeLetters X).ι period (rangeSection (routeLetters X).K)
      (starRingEnd (routeLetters X).K.K) (routeFamilyPl X R) (namePl D.residuePalette (routeLetters X).ι period plN)
      k := by
  obtain ⟨W, c, hc, hW⟩ : ∃ (G : MarkedRectangularOperator D.residuePalette (fun _ : Fin 1 => s)
      (fun _ : Fin 1 => s) 0 0) (c : D.presentation.field.K), c ≠ 0 ∧
      ∀ y x : Fin 1 → Fin q ⊕ Fin q, G.table y x = if y 0 = x 0 ∧ shoreSide (x 0) = s then c else 0 := by
    cases s
    · exact wireGadget_of_control DL.control
    · exact wireGadget_of_control DR.control
  have hNo : (routeLetters X).bankN s M ∈ (routeTable X R).oldLetters := (routeLetters X).bankKey_mem s M
  have hN1 : (routeLetters X).bankN s M ≠ (routeTable X R).L.strandL :=
    fun e => (routeTable X R).physicalLetters.1 (e ▸ hNo)
  have hN2 : (routeLetters X).bankN s M ≠ (routeTable X R).L.strandR :=
    fun e => (routeTable X R).physicalLetters.2.1 (e ▸ hNo)
  have hAs : (routeTable X R).L.strand s = (routeTable X R).L.strandL ∨
      (routeTable X R).L.strand s = (routeTable X R).L.strandR := by
    cases s
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hfA : tableRailFine (routeTable X R).L (routeLetters X).fine ((routeTable X R).L.strand s) = [s] := by
    cases s
    · simp [tableRailFine, PhysicalLabels.strand]
    · simp [tableRailFine, PhysicalLabels.strand, (routeStrands_ne X R).symm]
  have hfN : tableRailFine (routeTable X R).L (routeLetters X).fine ((routeLetters X).bankN s M) = [s, s] := by
    simp only [tableRailFine, hN1, hN2, ↓reduceIte]
    exact EvenTableInputs.bank_fine (E := routeLetters X) s M
  have hcN : (routeLetters X).current ((routeLetters X).bankN s M) = [0, 0] :=
    EvenTableInputs.bank_current (E := routeLetters X) s M
  have hfU : wordFine (tableRailFine (routeTable X R).L (routeLetters X).fine)
      [((routeLetters X).bankN s M, true)] = [s, s] := by simp [wordFine, orFine, hfN]
  have hfV : wordFine (tableRailFine (routeTable X R).L (routeLetters X).fine)
      [((routeTable X R).L.strand s, true), ((routeTable X R).L.strand s, false)] = [s, s] := by
    simp [wordFine, orFine, hfA]
  have hX : (wordFine (tableRailFine (routeTable X R).L (routeLetters X).fine)
      [((routeLetters X).bankN s M, true)]).length = 1 + 1 := by rw [hfU]; rfl
  have hY : (wordFine (tableRailFine (routeTable X R).L (routeLetters X).fine)
      [((routeTable X R).L.strand s, true), ((routeTable X R).L.strand s, false)]).length = 1 + 1 := by
    rw [hfV]; rfl
  have hconst : ∀ j : Fin (1 + 1), Fin.append (fun _ : Fin 1 => s) (fun _ : Fin 1 => s) j = s := fun j =>
    Fin.addCases (fun i => by rw [Fin.append_left]) (fun i => by rw [Fin.append_right]) j
  have hzero : ∀ j : Fin (1 + 1), Fin.append (0 : Fin 1 → D.residuePalette.PortCurrent) 0 j = 0 := fun j =>
    Fin.addCases (fun i => by rw [Fin.append_left]; rfl) (fun i => by rw [Fin.append_right]; rfl) j
  have hgU : ∀ m < (wordFine (tableRailFine (routeTable X R).L (routeLetters X).fine)
      [((routeLetters X).bankN s M, true)]).length, (wordFine (tableRailFine (routeTable X R).L (routeLetters X).fine)
        [((routeLetters X).bankN s M, true)]).getD m false = s := by
    intro m hm
    rw [hfU] at hm ⊢
    have hm2 : m < 2 := by simpa using hm
    interval_cases m <;> rfl
  have hgV : ∀ m < (wordFine (tableRailFine (routeTable X R).L (routeLetters X).fine)
      [((routeTable X R).L.strand s, true), ((routeTable X R).L.strand s, false)]).length,
      (wordFine (tableRailFine (routeTable X R).L (routeLetters X).fine)
        [((routeTable X R).L.strand s, true), ((routeTable X R).L.strand s, false)]).getD m false = s := by
    intro m hm
    rw [hfV] at hm ⊢
    have hm2 : m < 2 := by simpa using hm
    interval_cases m <;> rfl
  have hwU0 : wordCurrent (localExt D.residuePalette period (routeLetters X).ι)
      (fun n => (tableRailCurrent D.residuePalette (routeTable X R).L (routeLetters X).current n).map
        (D.residuePalette.loosenCurrent period)) [((routeLetters X).bankN s M, true)] = [0, 0] := by
    simp [wordCurrent, orCurrent, tableRailCurrent, hN1, hN2, hcN, D.residuePalette.loosenCurrent_zero]
  have hwV0 : wordCurrent (localExt D.residuePalette period (routeLetters X).ι)
      (fun n => (tableRailCurrent D.residuePalette (routeTable X R).L (routeLetters X).current n).map
        (D.residuePalette.loosenCurrent period))
      [((routeTable X R).L.strand s, true), ((routeTable X R).L.strand s, false)] = [0, 0] := by
    simp [wordCurrent, orCurrent, tableRailCurrent, hAs, D.residuePalette.loosenCurrent_zero]
  have getD00 : ∀ m : ℕ,
      ([0, 0] : List (localExt D.residuePalette period (routeLetters X).ι).PortCurrent).getD m 0 = 0 := by
    intro m
    rcases m with _ | _ | m <;> rfl
  have uEq : (Fin.append (fun _ : Fin 1 => s) (fun _ : Fin 1 => s)) ∘ Fin.cast hX =
      fun j => (wordFine (tableRailFine (routeTable X R).L (routeLetters X).fine)
        [((routeLetters X).bankN s M, true)]).getD j.val false :=
    funext fun j => by rw [Function.comp_apply, hconst, hgU j.val j.isLt]
  have vEq : (Fin.append (fun _ : Fin 1 => s) (fun _ : Fin 1 => s)) ∘ Fin.cast hY =
      fun j => (wordFine (tableRailFine (routeTable X R).L (routeLetters X).fine)
        [((routeTable X R).L.strand s, true), ((routeTable X R).L.strand s, false)]).getD j.val false :=
    funext fun j => by rw [Function.comp_apply, hconst, hgV j.val j.isLt]
  have pEq : (D.residuePalette.loosenCurrent period ∘ Fin.append (0 : Fin 1 → D.residuePalette.PortCurrent) 0) ∘
      Fin.cast hX = fun j => currentAt (localExt D.residuePalette period (routeLetters X).ι)
        (wordCurrent (localExt D.residuePalette period (routeLetters X).ι)
          (fun n => (tableRailCurrent D.residuePalette (routeTable X R).L (routeLetters X).current n).map
            (D.residuePalette.loosenCurrent period)) [((routeLetters X).bankN s M, true)]) j :=
    funext fun j => by
      rw [Function.comp_apply, Function.comp_apply, hzero, D.residuePalette.loosenCurrent_zero]
      unfold currentAt
      rw [hwU0, getD00]
  have qEq : (D.residuePalette.loosenCurrent period ∘ Fin.append (0 : Fin 1 → D.residuePalette.PortCurrent) 0) ∘
      Fin.cast hY = fun j => currentAt (localExt D.residuePalette period (routeLetters X).ι)
        (wordCurrent (localExt D.residuePalette period (routeLetters X).ι)
          (fun n => (tableRailCurrent D.residuePalette (routeTable X R).L (routeLetters X).current n).map
            (D.residuePalette.loosenCurrent period))
          [((routeTable X R).L.strand s, true), ((routeTable X R).L.strand s, false)]) j :=
    funext fun j => by
      rw [Function.comp_apply, Function.comp_apply, hzero, D.residuePalette.loosenCurrent_zero]
      unfold currentAt
      rw [hwV0, getD00]
  have hG1 := ResiduePalette.currentCodeMapBank_coefficientExtend (routeLetters X).ι (routeLetters X).ι_emb
    (ResiduePalette.currentCodeMapBank_phaseLoosened period (D.residuePalette.table_mem (W.parallel W)))
  have hN := (localExt D.residuePalette period (routeLetters X).ι).currentCodeMapBank_recastCuts hG1 hX hY uEq vEq
    pEq qEq (colouringCast hX) (colouringCast hY) (Matrix.submatrix_one_equiv (colouringCast hX))
    (Matrix.submatrix_one_equiv (colouringCast hY))
  have hletN : (routeLetters X).bankN s M ∈ (routeTable X R).oldLetters ∨
      ∃ s', (routeLetters X).bankN s M = (routeTable X R).L.strand s' := Or.inl hNo
  have hletA : (routeTable X R).L.strand s ∈ (routeTable X R).oldLetters ∨
      ∃ s', (routeTable X R).L.strand s = (routeTable X R).L.strand s' := Or.inr ⟨s, rfl⟩
  have hιc : (routeLetters X).ι c ≠ 0 := (map_ne_zero _).mpr hc
  refine (plusCore X R ex).couponMem_of_physical D.residuePalette (routeLetters X).ι period
    (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K) (plusCore_rangeSection X R ex)
    (routeFamilyPl X R) (namePl D.residuePalette (routeLetters X).ι period plN)
    (tableRailFine (routeTable X R).L (routeLetters X).fine)
    (fun n b c => (routeLetters X).K.complexEmbedding (tableRailEmbed (routeTable X R).L (routeLetters X).embed n b c))
    (fun n => (tableRailCurrent D.residuePalette (routeTable X R).L (routeLetters X).current n).map
      (D.residuePalette.loosenCurrent period)) k [((routeLetters X).bankN s M, true)]
    [((routeTable X R).L.strand s, true), ((routeTable X R).L.strand s, false)] (by rw [hwk]) (by rw [hwk])
    (fun a ha => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      subst ha
      rw [plusCore_nameIdx]
      exact routePlaced_rail hplaced hletN)
    (fun a ha => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rw [plusCore_nameIdx]
      rcases ha with rfl | rfl <;> exact routePlaced_rail hplaced hletA)
    hN (((routeLetters X).ι c * (routeLetters X).ι c)⁻¹)
    (inv_ne_zero (mul_ne_zero hιc hιc)) ?_
  intro o i ho hi
  obtain ⟨z, x, rfl, hz, hx⟩ := valid_pair ho
  obtain ⟨tt, rfl, -⟩ : ∃ tt, i = [tt] ∧ tt < (routeTable X R).alphabet.dim ((routeLetters X).bankN s M) := by
    rcases hi with _ | ⟨h1, _ | _⟩
    exact ⟨_, rfl, h1⟩
  have dimA : (routeTable X R).alphabet.dim ((routeTable X R).L.strand s) = q := (routeTable X R).dim_strand s
  have hzq : z < q := dimA ▸ hz
  have hxq : x < q := dimA ▸ hx
  have eA : (fun b c => (routeLetters X).K.complexEmbedding
      (tableRailEmbed (routeTable X R).L (routeLetters X).embed ((routeTable X R).L.strand s) b c)) = railEmbed s := by
    funext b' c'
    cases s
    · simp only [tableRailEmbed, PhysicalLabels.strand, Bool.false_eq_true, ↓reduceIte, railEmbed]
      split_ifs <;> simp
    · simp only [tableRailEmbed, PhysicalLabels.strand, ↓reduceIte, (routeStrands_ne X R).symm, railEmbed]
      split_ifs <;> simp
  have eEA : ∀ (b : Bool) (j : ℕ) (hj : j < q) (y : Fin q ⊕ Fin q),
      orEmbed (fun n b c => (routeLetters X).K.complexEmbedding
        (tableRailEmbed (routeTable X R).L (routeLetters X).embed n b c)) ((routeTable X R).L.strand s, b) j [y] =
        if y = strandColour s ⟨j, hj⟩ then 1 else 0 := by
    intro b j hj y
    have e' : orEmbed (fun n b c => (routeLetters X).K.complexEmbedding
        (tableRailEmbed (routeTable X R).L (routeLetters X).embed n b c)) ((routeTable X R).L.strand s, b) =
        orEmbed (fun _ => railEmbed s) ((routeTable X R).L.strand s, b) := by
      funext j' w
      cases b
      · exact congrFun (congrFun eA j') w
      · exact congrArg star (congrFun (congrFun eA j') w.reverse)
    rw [e', orEmbed_rail s _ b hj y]
  have wU : ∀ x0 x1 : Fin q ⊕ Fin q, wordEmbed (tableRailFine (routeTable X R).L (routeLetters X).fine)
      (fun n b c => (routeLetters X).K.complexEmbedding
        (tableRailEmbed (routeTable X R).L (routeLetters X).embed n b c)) [((routeLetters X).bankN s M, true)]
      [tt] [x0, x1] = star ((routeLetters X).K.complexEmbedding
        ((routeLetters X).embed ((routeLetters X).bankN s M) tt [x1, x0])) := by
    intro x0 x1
    have hl2 : (orFine (tableRailFine (routeTable X R).L (routeLetters X).fine)
        ((routeLetters X).bankN s M, true)).length = 2 := by simp [orFine, hfN]
    simp only [wordEmbed, hl2, List.take_succ_cons, List.take_zero, List.drop_succ_cons, List.drop_zero]
    simp [orEmbed, tableRailEmbed, hN1, hN2]
  have wV : ∀ y0 y1 : Fin q ⊕ Fin q, wordEmbed (tableRailFine (routeTable X R).L (routeLetters X).fine)
      (fun n b c => (routeLetters X).K.complexEmbedding
        (tableRailEmbed (routeTable X R).L (routeLetters X).embed n b c))
      [((routeTable X R).L.strand s, true), ((routeTable X R).L.strand s, false)] [z, x] [y0, y1] =
      (if y0 = strandColour s ⟨z, hzq⟩ then 1 else 0) * (if y1 = strandColour s ⟨x, hxq⟩ then 1 else 0) := by
    intro y0 y1
    have hl1 : ∀ b, (orFine (tableRailFine (routeTable X R).L (routeLetters X).fine)
        ((routeTable X R).L.strand s, b)).length = 1 := fun b => by cases b <;> simp [orFine, hfA]
    simp only [wordEmbed, hl1, List.take_succ_cons, List.take_zero, List.drop_succ_cons, List.drop_zero,
      eEA true z hzq, eEA false x hxq]
    simp
  have hφ : ∀ (p p' : Prop) [Decidable p] [Decidable p'],
      D.presentation.field.complexEmbedding ((if p then c else 0) * (if p' then c else 0)) =
        (if p then D.presentation.field.complexEmbedding c else 0) *
          (if p' then D.presentation.field.complexEmbedding c else 0) := by
    intro p p' _ _
    split_ifs <;> simp
  rw [htk, routeClosureChart_entry X R s M tt z x hzq hxq, sum_colouringCast hX, sum_fin_two_append]
  simp only [sum_colouringCast hY, Matrix.submatrix_apply, Equiv.apply_symm_apply, Matrix.map_apply,
    ofFn_colouringCast_symm, sum_fin_two_append, ofFn_append_pair, table_parallel, hW, wU, wV, hφ]
  rw [collapse_closure (strandColour s ⟨z, hzq⟩) (strandColour s ⟨x, hxq⟩) (fun y => shoreSide y = s)
    (shoreSide_strandColour s _) (shoreSide_strandColour s _) (D.presentation.field.complexEmbedding c)
    (fun x0 x1 => star ((routeLetters X).K.complexEmbedding
      ((routeLetters X).embed ((routeLetters X).bankN s M) tt [x1, x0])))]
  rw [EvenTableInputs.bankCoord_colour (E := routeLetters X) s M tt ⟨x, hxq⟩ ⟨z, hzq⟩]
  have hφc : D.presentation.field.complexEmbedding c ≠ 0 := (map_ne_zero _).mpr hc
  simp only [map_mul, map_inv₀, (routeLetters X).ι_emb, (routeLetters X).star_emb]
  field_simp

end Route

end SymPlGH.Paper.Section14Record
