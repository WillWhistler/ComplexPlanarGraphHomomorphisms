module

public import SymPlGH.Paper.Section14RecordPlusDatumProgramsTables
public import SymPlGH.Paper.Section14RecordProgramGather

/-!
# The fixed tensors of the catalogue at the matrix of the datum, as a program (Section 14.10)

A label names a fixed tensor of the catalogue in one of three ways (`plusCatalogue`, `fixed`): a gather map of four
optional vacua, coded in the label; the number `1`, a box of the entrance or its completed map; or an occurrence of the
table of the route.

* The normalization of a list of factors reads its vacua only through their currents (`vnormE_alike`), so the key of
  a gather map depends on the four vacua only through their currents, one of finitely many quadruples
  (`gatherExpr_alike`). The coupon of a gather map is then a table on these quadruples and the words
  (`gatherTabP`), read at the currents of the vacua decoded from the label (`gatherPartP`).
* The labels of the boxes of the entrance lie below a cut (`entRecipe_lt`), so the coupons named by the number `1`,
  the boxes of the entrance and the occurrences of the route are one table on the labels and the words (`tagTabP`).

`datumFixedP` reads the words spelled out and chooses between the two (`datumFixedP_run`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity SymPlGH.Complexity.Structured
  SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record
  SymPlGH.TwoSorted FieldReaderCycle SymPlGH.Paper.Section14RecordKit
open SymPlGH.Record.Direct.CompileProg (PB ifProgram ifProgram_run andP andP_run)
open SymPlGH.Record.Direct.CoreProg (natProgram natProgram_run natMulProgram natMulProgram_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (addP addP_run subP subP_run isNatProgram isNatProgram_run ltP ltP_run notP notP_run)

/-! ## The normalization reads the vacua through their currents -/

section Alike

variable {K : Type} [Field K] [StarRing K] {T : ReplayTable K} {X : T.FoldedExtraction} (F : FuseAddrs)
  (ws : WordProgram)

theorem idOpt_alike {o o' : Option ℕ} (h : o.map X.vacLetter = o'.map X.vacLetter) : X.idOpt F o = X.idOpt F o' := by
  cases o <;> cases o' <;> simp_all [ReplayTable.FoldedExtraction.idOpt]

theorem vjoinE_alike {ω ω' : ℕ} (h : X.vacLetter ω = X.vacLetter ω') {o o' : Option ℕ}
    (ho : o.map X.vacLetter = o'.map X.vacLetter) : X.vjoinE F ω o = X.vjoinE F ω' o' := by
  cases o <;> cases o' <;> simp_all [ReplayTable.FoldedExtraction.vjoinE, ReplayTable.FoldedExtraction.idOpt]

theorem tauOpt_alike (x : ℕ) {o o' : Option ℕ} (ho : o.map X.vacLetter = o'.map X.vacLetter) :
    X.tauOpt F ws x o = X.tauOpt F ws x o' := by
  cases o <;> cases o' <;> simp_all [ReplayTable.FoldedExtraction.tauOpt]

theorem vprependE_alike {p p' : Option ℕ × Bool} (hp : FactorAlike X p p') {fb fa fb' fa' : Option ℕ}
    (hb : fb.map X.vacLetter = fb'.map X.vacLetter) (ha : fa.map X.vacLetter = fa'.map X.vacLetter) :
    X.vprependE F ws p.1 p.2 fb fa = X.vprependE F ws p'.1 p'.2 fb' fa' := by
  obtain ⟨o, s⟩ := p
  obtain ⟨o', s'⟩ := p'
  obtain ⟨hs, ho⟩ := hp
  simp only at hs ho
  subst hs
  cases o with
  | none =>
      cases o' with
      | none =>
          simp only [ReplayTable.FoldedExtraction.vprependE]
          rw [idOpt_alike F hb, idOpt_alike F ha]
      | some _ => cases ho
  | some ω =>
      cases o' with
      | none => cases ho
      | some ω' =>
          simp only [Option.map_some, Option.some.injEq] at ho
          cases s
          · have hc := (cross_alike (ws.word (F.letter (X.vacLetter ω) true)) hb).1
            simp only [ReplayTable.FoldedExtraction.vprependE, Bool.false_eq_true, ite_false, ← ho]
            rw [idOpt_alike F hc, vjoinE_alike F ho ha, tauOpt_alike F ws _ hb, idOpt_alike F ha]
          · simp only [ReplayTable.FoldedExtraction.vprependE, ite_true]
            rw [vjoinE_alike F ho hb, idOpt_alike F ha]

/-- **Alike lists of factors have the same normalization.** -/
theorem vnormE_alike : ∀ {fs fs' : List (Option ℕ × Bool)}, FactorsAlike X fs fs' →
    X.vnormE F ws fs = X.vnormE F ws fs'
  | [], [], _ => rfl
  | p :: fs, p' :: fs', List.Forall₂.cons hp h => by
      obtain ⟨h1, h2, -⟩ := vnorm_alike F ws h
      simp only [ReplayTable.FoldedExtraction.vnormE]
      rw [vprependE_alike F ws hp h1 h2, idOpt_alike F hp.2, vnormE_alike h]

end Alike

/-! ## The gather maps -/

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]

local notation "𝕋" => routeTable X (routeTyping X)
local notation "κR" => routeKeyData X (routeTyping X)
local notation "ℰ" => kitExtra X (routeBlocks X) (routeBanks X)

/-- The quadruples of optional numbers. -/
abbrev Quad : Type := Option ℕ × Option ℕ × Option ℕ × Option ℕ

/-- **The currents of four optional vacua.** -/
def quadCurrents (p : Quad) : Quad :=
  (p.1.map (routeExtraction X).vacLetter, p.2.1.map (routeExtraction X).vacLetter,
    p.2.2.1.map (routeExtraction X).vacLetter, p.2.2.2.map (routeExtraction X).vacLetter)

/-- **The key of a gather map depends on the four vacua only through their currents.** -/
theorem gatherExpr_alike {p p' : Quad} (h : quadCurrents X p = quadCurrents X p') :
    gatherExpr X p.1 p.2.1 p.2.2.1 p.2.2.2 = gatherExpr X p'.1 p'.2.1 p'.2.2.1 p'.2.2.2 := by
  simp only [quadCurrents, Prod.mk.injEq] at h
  obtain ⟨h1, h2, h3, h4⟩ := h
  unfold gatherExpr
  exact vnormE_alike _ _ (List.Forall₂.cons ⟨rfl, h1⟩ (List.Forall₂.cons ⟨rfl, h2⟩ (List.Forall₂.cons ⟨rfl, h3⟩
    (List.Forall₂.cons ⟨rfl, h4⟩ List.Forall₂.nil))))

open Classical in
/-- A quadruple of optional vacua with the given currents, if there is one. -/
def quadRep (k : Quad) : Quad := if h : ∃ p, quadCurrents X p = k then h.choose else (none, none, none, none)

/-- The key of the gather maps of the vacua with the given currents. -/
def gatherKeyAt (k : Quad) : PlusKey :=
  gatherKey X (quadRep X k).1 (quadRep X k).2.1 (quadRep X k).2.2.1 (quadRep X k).2.2.2

theorem gatherKeyAt_currents (p : Quad) :
    gatherKeyAt X (quadCurrents X p) = gatherKey X p.1 p.2.1 p.2.2.1 p.2.2.2 := by
  have h : ∃ p', quadCurrents X p' = quadCurrents X p := ⟨p, rfl⟩
  unfold gatherKeyAt quadRep
  rw [dif_pos h, gatherKey, gatherKey, gatherExpr_alike X h.choose_spec]

theorem quadCurrents_mem (p : Quad) : quadCurrents X p ∈ gatherConstKeys X := by
  have hm : ∀ o : Option ℕ, o.map (routeExtraction X).vacLetter ∈ optKeys X := fun o => by
    cases o with
    | none => exact List.mem_cons_self
    | some ω => exact List.mem_cons_of_mem _ (List.mem_map_of_mem (vacLetter_mem X ω))
  exact List.mem_flatMap.2 ⟨_, hm p.1, List.mem_flatMap.2 ⟨_, hm p.2.1,
    List.mem_flatMap.2 ⟨_, hm p.2.2.1, List.mem_map.2 ⟨_, hm p.2.2.2, rfl⟩⟩⟩⟩

/-- The currents of the vacua with the words of their gather maps. -/
def gatherTabKeys : List (Quad × (Word × Word)) :=
  (gatherConstKeys X).map fun k => (k, plusWords 𝕋 κR (gatherKeyAt X k))

/-- **The coupon of a gather map at the currents of its vacua and two words**, a table. -/
def gatherTabP : Program (Quad × (Word × Word)) (Option ℕ) (prodBitEncoding quadBits (prodBitEncoding WB WB))
    (optionBitEncoding NB) :=
  fixedFiniteValueTableProgram (prodBitEncoding quadBits (prodBitEncoding WB WB)) (optionBitEncoding NB)
    (gatherTabKeys X) (fun p => (keyAt X (routeTyping X) ℰ (gatherKeyAt X p.1) p.2.1 p.2.2).map Fin.val) none

theorem gatherTabP_run (p : Quad) (u v : Word) :
    (gatherTabP X).run (quadCurrents X p, (u, v)) =
      (keyAt X (routeTyping X) ℰ (gatherKey X p.1 p.2.1 p.2.2.1 p.2.2.2) u v).map Fin.val := by
  by_cases hm : (quadCurrents X p, (u, v)) ∈ gatherTabKeys X
  · rw [gatherTabP, fixedFiniteValueTableProgram_mem _ _ _ _ _ _ hm]
    simp only [gatherKeyAt_currents]
  · rw [gatherTabP, EvenProg.table_run_of_not_mem _ _ _ _ _ _ hm, ← gatherKeyAt_currents]
    unfold keyAt
    rw [dif_neg]
    · rfl
    · rintro ⟨-, hw⟩
      exact hm (List.mem_map.2 ⟨_, quadCurrents_mem X p, by rw [hw]⟩)

/-! ## The labels of the boxes of the entrance -/

/-- **The cut of the labels of the boxes of the entrance.** -/
def entCut : ℕ :=
  entBase X + 8 * (2 * ((routeEnt X).fieldCount false + (routeEnt X).fieldCount true + (routeEnt X).N) + 2) + 8

theorem entRecipe_lt {t : ℕ} {e : Expr} (h : entRecipe X t = some e) : t < entCut X := by
  have hf : ∀ b : Bool, (routeEnt X).fieldCount b ≤
      (routeEnt X).fieldCount false + (routeEnt X).fieldCount true := fun b => by cases b <;> omega
  have h' := hf (decide ((t - entBase X) / 8 % 2 = 1))
  unfold entRecipe at h
  simp only at h
  unfold entCut
  repeat' split at h
  all_goals first | (cases h; done) | omega

/-- The labels and words of the coupons named by the number `1`, the boxes of the entrance and the occurrences of
the route. -/
def tagTabKeys : List (ℕ × (Word × Word)) :=
  [(unitTag X, plusWords 𝕋 κR unitKey)] ++
    (List.range (entCut X)).filterMap (fun t => (entRecipe X t).map fun e => (t, plusWords 𝕋 κR (entKey X e))) ++
    ((κR).keys (T := 𝕋)).filterMap fun k => match k with
      | .occ l a b => some (l, (a, b))
      | _ => none

/-- **The fixed tensor of a label at two spelled words.** -/
def fixedAt (t : ℕ) (u v : Word) : Option (Fin (plusRD X (routeTyping X) ℰ).signature.coupons) :=
  match gatherOf X t with
  | some key => keyAt X (routeTyping X) ℰ key u v
  | none => match entRecipe X t with
    | some e => keyAt X (routeTyping X) ℰ (entKey X e) u v
    | none => oldAt X (routeTyping X) ℰ (.occ t u v) u v

/-- Whether a label names a gather map of four vacua. -/
def IsGatherTag (t : ℕ) : Prop := entBase X ≤ t ∧ (t - entBase X) % 8 = 3

instance (t : ℕ) : Decidable (IsGatherTag X t) := inferInstanceAs (Decidable (_ ∧ _))

/-- **The coupon named by the number `1`, a box of the entrance or an occurrence of the route**, a table. -/
def tagTabP : Program (ℕ × (Word × Word)) (Option ℕ) (prodBitEncoding NB (prodBitEncoding WB WB))
    (optionBitEncoding NB) :=
  fixedFiniteValueTableProgram (prodBitEncoding NB (prodBitEncoding WB WB)) (optionBitEncoding NB)
    (tagTabKeys X) (fun p => (fixedAt X p.1 p.2.1 p.2.2).map Fin.val) none

theorem keyAt_words_of_isSome {key : PlusKey} {u v : Word} (h : (keyAt X (routeTyping X) ℰ key u v).isSome) :
    plusWords 𝕋 κR key = (u, v) := by
  unfold keyAt at h
  split_ifs at h with hk
  · exact hk.2
  · cases h

theorem tagTabP_run {t : ℕ} (ht : ¬ IsGatherTag X t) (u v : Word) :
    (tagTabP X).run (t, (u, v)) = (fixedAt X t u v).map Fin.val := by
  by_cases hm : (t, (u, v)) ∈ tagTabKeys X
  · exact fixedFiniteValueTableProgram_mem _ _ _ _ _ _ hm
  rw [tagTabP, EvenProg.table_run_of_not_mem _ _ _ _ _ _ hm]
  symm
  rw [Option.map_eq_none_iff, ← Option.not_isSome_iff_eq_none]
  intro hs
  apply hm
  unfold IsGatherTag at ht
  by_cases hu : t = unitTag X
  · subst hu
    have hw : plusWords 𝕋 κR unitKey = (u, v) := by
      unfold fixedAt at hs
      rw [gatherOf_unit] at hs
      exact keyAt_words_of_isSome X hs
    exact List.mem_append_left _ (List.mem_append_left _ (by rw [hw]; exact List.mem_singleton_self _))
  · have hg : gatherOf X t = none := by
      unfold gatherOf
      simp only [ht, hu, ↓reduceIte]
    unfold fixedAt at hs
    rw [hg] at hs
    cases he : entRecipe X t with
    | some e =>
        rw [he] at hs
        have hw := keyAt_words_of_isSome X hs
        refine List.mem_append_left _ (List.mem_append_right _ (List.mem_filterMap.2 ⟨t,
          List.mem_range.2 (entRecipe_lt X he), ?_⟩))
        rw [he]
        simp only [Option.map_some, hw]
    | none =>
        rw [he] at hs
        unfold oldAt at hs
        split_ifs at hs with hk
        · exact List.mem_append_right _ (List.mem_filterMap.2 ⟨_, hk.1, rfl⟩)
        · cases hs

/-! ## The program of the fixed tensors -/

section Decode

variable {J : Type} {eJ : BitEncoding J}

/-- **The current of the optional vacuum of a code**: none at `0`, the current of the vacuum `c - 1` at `c`. -/
def codeCurrentP (c : Program J ℕ eJ NB) : Program J (Option ℕ) eJ optNB :=
  ifProgram (isNatProgram c 0) (constant eJ optNB none) (gSomeP (gVLP X (subP c (natProgram 1))))

theorem codeCurrentP_run (c : Program J ℕ eJ NB) (j : J) :
    (codeCurrentP X c).run j = (gatherOptDecode (c.run j)).map (routeExtraction X).vacLetter := by
  by_cases h : c.run j = 0 <;> simp [codeCurrentP, h, gatherOptDecode, constant_run, natProgram_run]

end Decode

/-- The context of a fixed tensor: the label and two words. -/
abbrev FixedIn : Type := ℕ × (Word × Word)

/-- The encoding of the context of a fixed tensor. -/
abbrev fixedInBits : BitEncoding FixedIn := prodBitEncoding NB (prodBitEncoding WB WB)

/-- The code of the four optional vacua of a gather label. -/
def gatherCodeP : Program FixedIn ℕ fixedInBits NB :=
  divTwo.comp (divTwo.comp (divTwo.comp (subP (projectFirst NB _) (natProgram (entBase X)))))

theorem gatherCodeP_run (t : ℕ) (u v : Word) : (gatherCodeP X).run (t, (u, v)) = (t - entBase X) / 8 := by
  simp only [gatherCodeP, Program.comp_run, divTwo_run, subP_run, projectFirst_run, natProgram_run]
  omega

/-- The four optional vacua of a gather label, decoded. -/
def quadOfCode (c : ℕ) : Quad :=
  (gatherOptDecode (Nat.unpair (Nat.unpair c).1).1, gatherOptDecode (Nat.unpair (Nat.unpair c).1).2,
    gatherOptDecode (Nat.unpair (Nat.unpair c).2).1, gatherOptDecode (Nat.unpair (Nat.unpair c).2).2)

/-- The currents of the four optional vacua of a gather label. -/
def gatherCurrentsP : Program FixedIn Quad fixedInBits quadBits :=
  let ab : Program FixedIn (ℕ × ℕ) fixedInBits (prodBitEncoding NB NB) := unpairProgram.comp (gatherCodeP X)
  let a : Program FixedIn (ℕ × ℕ) fixedInBits (prodBitEncoding NB NB) := unpairProgram.comp ((projectFirst NB NB).comp ab)
  let b : Program FixedIn (ℕ × ℕ) fixedInBits (prodBitEncoding NB NB) := unpairProgram.comp ((projectSecond NB NB).comp ab)
  (codeCurrentP X ((projectFirst NB NB).comp a)).fanout ((codeCurrentP X ((projectSecond NB NB).comp a)).fanout
    ((codeCurrentP X ((projectFirst NB NB).comp b)).fanout (codeCurrentP X ((projectSecond NB NB).comp b))))

theorem gatherCurrentsP_run (t : ℕ) (u v : Word) :
    (gatherCurrentsP X).run (t, (u, v)) = quadCurrents X (quadOfCode ((t - entBase X) / 8)) := by
  simp only [gatherCurrentsP, Program.fanout_run, codeCurrentP_run, Program.comp_run, projectFirst_run,
    projectSecond_run, unpairProgram_run, gatherCodeP_run, quadCurrents, quadOfCode]

/-- **The coupon of a gather map named by a label and two spelled words.** -/
def gatherPartP : Program FixedIn (Option ℕ) fixedInBits (optionBitEncoding NB) :=
  (gatherTabP X).comp ((gatherCurrentsP X).fanout (projectSecond NB _))

theorem gatherPartP_run {t : ℕ} (ht : IsGatherTag X t) (u v : Word) :
    (gatherPartP X).run (t, (u, v)) = (fixedAt X t u v).map Fin.val := by
  simp only [gatherPartP, Program.comp_run, Program.fanout_run, projectSecond_run, gatherCurrentsP_run]
  rw [gatherTabP_run]
  unfold fixedAt gatherOf
  rw [if_pos (show entBase X ≤ t ∧ (t - entBase X) % 8 = 3 from ht)]
  rfl

/-- Whether a label names a gather map, by arithmetic. -/
def isGatherP : Program FixedIn Bool fixedInBits BB :=
  andP (notP (ltP (projectFirst NB _) (natProgram (entBase X))))
    (isNatProgram (subP (subP (projectFirst NB _) (natProgram (entBase X))) (natMulProgram (natProgram 8) (gatherCodeP X))) 3)

theorem isGatherP_run (t : ℕ) (u v : Word) : (isGatherP X).run (t, (u, v)) = decide (IsGatherTag X t) := by
  simp only [isGatherP, andP_run, notP_run, ltP_run, isNatProgram_run, subP_run, natMulProgram_run, natProgram_run,
    projectFirst_run, gatherCodeP_run, IsGatherTag]
  by_cases h : entBase X ≤ t
  · have e : t - entBase X - 8 * ((t - entBase X) / 8) = (t - entBase X) % 8 := by omega
    simp [h, e, Nat.not_lt.2 h]
  · simp [h, Nat.lt_of_not_le h]

/-- **The fixed tensor of a label at two words**, by a machine: the words spelled out, then the gather maps or the
table of the other labels. -/
def datumFixedP : Program FixedIn (Option ℕ) fixedInBits (optionBitEncoding NB) :=
  (ifProgram (isGatherP X) (gatherPartP X) (tagTabP X)).comp
    ((projectFirst NB _).fanout ((datumFlatWordP X ((projectFirst WB WB).comp (projectSecond NB _))).fanout
      (datumFlatWordP X ((projectSecond WB WB).comp (projectSecond NB _)))))

theorem datumFixedP_run (t : ℕ) (u v : Word) :
    (datumFixedP X).run (t, (u, v)) = ((plusCatalogue X (routeBlocks X) (routeBanks X)).fixed t u v).map Fin.val := by
  rw [plusCatalogue_fixed_eq]
  show _ = (fixedAt X t (flatWord (routeBlocks X).wl u) (flatWord (routeBlocks X).wl v)).map Fin.val
  simp only [datumFixedP, Program.comp_run, Program.fanout_run, ifProgram_run, projectFirst_run, projectSecond_run,
    datumFlatWordP_run, isGatherP_run]
  by_cases ht : IsGatherTag X t
  · simp only [ht, decide_true, ↓reduceIte]
    exact gatherPartP_run X ht _ _
  · simp only [ht, decide_false, Bool.false_eq_true, ↓reduceIte]
    exact tagTabP_run X ht _ _

end SymPlGH.Paper.Section14Record
