module

public import SymPlGH.Paper.Section14PlusDiscTextGeometryKeyDet

/-!
# The keys of all nodes at the leaf zero and the keys of the plane, as programs (Lemma 14.36)

The program of a node (`nodeKKP`) chooses the rule of its kind; at a node below the content of the plane it prints the
keys of the node at the leaf zero (`Record.keys0`) when the data programs are right at the node (`KData`) and the
table holds the keys of its children (`nodeKKP_run`). The fold over the nodes (`keyFoldP`), capped by `C · (s + 1) ^ e`,
prints the keys of all nodes below the content, none at the others (`keyTab`, `keyFoldP_run`); and the keys of the
plane are the keys of its node at the leaf zero moved to the leaf `o₀` of the plane, those of nodes with a word that is
not empty (`keysP`, `keysP_run`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Record.Direct SymPlGH.NativeOwner
open SymPlGH.Paper.Section14Record SymPlGH.Paper.Decorations
open SymPlGH.Record.Direct.CompileProg (ifProgram ifProgram_run)
open SymPlGH.Record.Direct.CoreProg (natProgram natProgram_run wordLens)
open SymPlGH.Evaluation.Odd.Record.EvenProg (getDP getDP_run appP appP_run singleProgram singleProgram_run
  isNatProgram isNatProgram_run boundedFold boundedFold_run)

variable {P : PlusData} (Cat : PlusCatalogue P) (CP : Cat.Programs) (K : RecordKit)
  (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature)
  {I : Type} {eI : BitEncoding I} (recP : Program I Record eI recordData) (lensI : Program I (List ℕ) eI LNB)
  (offP : Program (I × (ℕ × List Step)) ℕ (prodBitEncoding eI (prodBitEncoding NB stepsBits)) NB)
  (gapP : Program I (List ℕ) eI LNB)
  (bodyP : Program (I × (ℕ × ℕ)) (List Item) (prodBitEncoding eI (prodBitEncoding NB NB)) ItemsB)
  (tracesP : Program (I × ℕ) (Option (List (List Step × ℕ))) (prodBitEncoding eI NB)
    (optionBitEncoding (listBitEncoding traceBits)))
  (rotItemsP : Program (I × ℕ) (Option (List Item)) (prodBitEncoding eI NB) (optionBitEncoding ItemsB))
  (mcompP : Program (I × ℕ) Bool (prodBitEncoding eI NB) BB)
  (detSrcP : Program (I × ℕ) (Option (Bool × ℕ)) (prodBitEncoding eI NB) (optionBitEncoding (prodBitEncoding BB NB)))
  (cntP lcP : Program ((I × (ℕ × Bool)) × (RTree × ℕ)) ℕ
    (prodBitEncoding (prodBitEncoding eI (prodBitEncoding NB BB)) (prodBitEncoding rtreeBits NB)) NB)
  (rotMapP : Program (I × ℕ) (Option (List Item × Bool × Bool × ℕ)) (prodBitEncoding eI NB)
    (optionBitEncoding (prodBitEncoding ItemsB (prodBitEncoding BB (prodBitEncoding BB NB)))))
  (C e : ℕ)

/-- **The program of a node**: the rule of its kind at a kept node, no keys otherwise. -/
def nodeKKP : Program (KJ I) KK (kjB eI) kkB :=
  let t := kTagP (I := I) (eI := eI)
  let none : Program (KJ I) KK (kjB eI) kkB := constant _ kkB ([], [])
  ifProgram kMarkP
    (ifProgram (isNatProgram t 1) (cupKKP Cat CP recP) <|
      ifProgram (isNatProgram t 2) (juxtKKP offP bodyP) <|
      ifProgram (isNatProgram t 11) (juxtKKP offP bodyP) <|
      ifProgram (isNatProgram t 3) (placeKKP Cat CP recP lensI offP gapP tracesP) <|
      ifProgram (isNatProgram t 4) (rotateKKP Cat CP recP offP rotItemsP) <|
      ifProgram (isNatProgram t 5) (closeKKP offP) <|
      ifProgram (isNatProgram t 6) (applyKKP offP) <|
      ifProgram (isNatProgram t 7) (scalarKKP offP) <|
      ifProgram (isNatProgram t 10) (detKKP Cat CP recP lensI gapP detSrcP cntP lcP C e) <|
      ifProgram (isNatProgram t 12) (mcompKKP offP mcompP) <|
      ifProgram (isNatProgram t 13) (bendKKP offP) <|
      ifProgram (isNatProgram t 15) (rotMapKKP Cat CP recP offP rotMapP) none)
    none

/-- **The data programs are right at the node `i`** of the kind `E`: the leaves of the children read by the rule,
and the datum of the kind. -/
def KData (i : ℕ) (x : I) : ENode → Prop
  | .juxt a _ => (bodyP.run (x, (i, a))).length =
        ((Record.envParts Cat K (recP.run x) leg i a).body.map fun bd => bd.items.length).getD 0 ∧
      KOffOK Cat K offP (recP.run x) x i [Step.tens_l] ∧ KOffOK Cat K offP (recP.run x) x i [Step.tens_r]
  | .mtensor a _ => (bodyP.run (x, (i, a))).length =
        ((Record.envParts Cat K (recP.run x) leg i a).body.map fun bd => bd.items.length).getD 0 ∧
      KOffOK Cat K offP (recP.run x) x i [Step.tens_l] ∧ KOffOK Cat K offP (recP.run x) x i [Step.tens_r]
  | .placeCup p a n => tracesP.run (x, i) = Record.placeData Cat K (recP.run x) leg i p a n ∧
      KOffOK Cat K offP (recP.run x) x i [Step.compL] ∧
      KOffOK Cat K offP (recP.run x) x i [Step.compR, Step.tens_r, Step.tens_l]
  | .rotate a k => rotItemsP.run (x, i) = Record.rotData K (recP.run x) a k ∧
      KOffOK Cat K offP (recP.run x) x i [Step.compR, Step.compL, Step.tens_r, Step.tens_l]
  | .close _ _ _ => KOffOK Cat K offP (recP.run x) x i [Step.compL]
  | .apply _ _ => KOffOK Cat K offP (recP.run x) x i [Step.compR]
  | .scalar _ _ => KOffOK Cat K offP (recP.run x) x i []
  | .detached t w => detSrcP.run (x, i) = Record.detData Cat K (recP.run x) t w
  | .mcomp a b => (mcompP.run (x, i) =
        match (Record.envParts Cat K (recP.run x) leg i a).disc, (Record.envParts Cat K (recP.run x) leg i b).port,
            ((recP.run x).exprLegs K b).map Prod.snd with
        | some Δ, some t, some T => (by classical exact decide (t.atoms = 0 ∧ GapsOK Cat (recP.run x).program Δ T))
        | _, _, _ => false) ∧
      KOffOK Cat K offP (recP.run x) x i [Step.compL] ∧ KOffOK Cat K offP (recP.run x) x i [Step.compR]
  | .bend _ _ => KOffOK Cat K offP (recP.run x) x i [Step.compR, Step.tens_r]
  | .rotMap tR tL j k => rotMapP.run (x, i) = Record.rotMapData Cat K (recP.run x) leg i tR tL j k ∧
      KOffOK Cat K offP (recP.run x) x i [Step.compR, Step.compR, Step.compL, Step.tens_r, Step.tens_l]
  | _ => True

/-- The nodes without entries. -/
theorem Record.keys0_of_none {r : Record} {i : ℕ} {E : ENode} (hE : r.exprs[i]? = some E)
    (hk : ∀ a b c d, E ≠ .cup a ∧ E ≠ .juxt a b ∧ E ≠ .mtensor a b ∧ E ≠ .placeCup a b c ∧ E ≠ .rotate a b ∧
      E ≠ .close a b c ∧ E ≠ .apply a b ∧ E ≠ .scalar a b ∧ E ≠ .mcomp a b ∧ E ≠ .bend a b ∧ E ≠ .rotMap a b c d)
    (hd : ∀ t w, E ≠ .detached t w) :
    Record.keys0 Cat K r leg i = ([], []) := by
  apply Record.keys0_nil
  obtain ⟨hi, he⟩ := List.getElem?_eq_some_iff.mp hE
  rw [Record.wrapEs.eq_1, dif_pos hi]
  simp only [he]
  rcases E with ⟨⟩ | ⟨a⟩ | ⟨a, b⟩ | ⟨a, b, c⟩ | ⟨a, b⟩ | ⟨a, b, c⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨⟩ | ⟨⟩ | ⟨t, w⟩ | ⟨a, b⟩ |
    ⟨a, b⟩ | ⟨a, b⟩ | ⟨⟩ | ⟨a, b, c, d⟩
  all_goals first
    | rfl
    | exact absurd rfl (hd _ _)
    | (exfalso; have := hk a 0 0 0; simp_all)
    | (exfalso; have := hk a b 0 0; simp_all)
    | (exfalso; have := hk a b c 0; simp_all)
    | (exfalso; have := hk a b c d; simp_all)

variable (tab : List KK) (i : ℕ) (x : I)

/-- At a node that is not kept the program prints no keys. -/
theorem nodeKKP_false (E : ENode) :
    (nodeKKP Cat CP recP lensI offP gapP bodyP tracesP rotItemsP mcompP detSrcP cntP lcP rotMapP C e).run
      (tab, ((false, (i, E)), x)) = ([], []) := by
  simp [nodeKKP, ifProgram_run, constant_run]

/-- **At a kept node the program prints the keys of the node at the leaf zero.** -/
theorem nodeKKP_run {E : ENode} (hE : (recP.run x).exprs[i]? = some E)
    (hl : lensI.run x = wordLens (Cat.plusProgram (recP.run x).program))
    (hg : gapP.run x = Record.gapPlan Cat K (recP.run x))
    (hb : Backward (recP.run x).program)
    (hcnt : ∀ s t c, cntP.run ((x, (i, s)), (t, c)) = Record.dCnt Cat K (recP.run x) i s t c)
    (hlc : ∀ s t c, lcP.run ((x, (i, s)), (t, c)) = Record.dLc Cat K (recP.run x) i s t c)
    (hfits : ∀ t w, DetFits Cat K recP gapP detSrcP tab true i x C e t w)
    (hdata : KData Cat K leg recP offP bodyP tracesP rotItemsP mcompP detSrcP rotMapP i x E)
    (htab : ∀ a ∈ E.refs, KTabOK Cat K leg (recP.run x) tab i a) :
    (nodeKKP Cat CP recP lensI offP gapP bodyP tracesP rotItemsP mcompP detSrcP cntP lcP rotMapP C e).run
      (tab, ((true, (i, E)), x)) = Record.keys0 Cat K (recP.run x) leg i := by
  have hsel : ∀ n : ℕ, (isNatProgram (kTagP (I := I) (eI := eI)) n).run (tab, ((true, (i, E)), x)) = decide (E.fields.1 = n) := by
    intro n; simp [kTagP, isNatProgram_run, enodeFieldsP_run]; exact decide_eq_decide.mpr Iff.rfl
  simp only [nodeKKP, ifProgram_run, hsel]
  simp only [kMarkP, Program.comp_run, projectFirst_run, projectSecond_run, ite_true]
  rcases E with ⟨⟩ | ⟨p⟩ | ⟨a, b⟩ | ⟨p, a, n⟩ | ⟨a, k⟩ | ⟨a, n, p⟩ | ⟨m, a⟩ | ⟨c, a⟩ | ⟨⟩ | ⟨⟩ | ⟨t, w⟩ | ⟨a, b⟩ |
    ⟨a, b⟩ | ⟨a, k⟩ | ⟨⟩ | ⟨tR, tL, j, k⟩
  all_goals simp only [ENode.fields, decide_eq_true_eq] at hdata ⊢
  all_goals simp only [ENode.refs, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq] at htab
  · simp only [show (0 : ℕ) ≠ 1 by omega, show (0 : ℕ) ≠ 2 by omega, show (0 : ℕ) ≠ 11 by omega,
      show (0 : ℕ) ≠ 3 by omega, show (0 : ℕ) ≠ 4 by omega, show (0 : ℕ) ≠ 5 by omega, show (0 : ℕ) ≠ 6 by omega,
      show (0 : ℕ) ≠ 7 by omega, show (0 : ℕ) ≠ 10 by omega, show (0 : ℕ) ≠ 12 by omega,
      show (0 : ℕ) ≠ 13 by omega, show (0 : ℕ) ≠ 15 by omega, ite_false, constant_run]
    exact (Record.keys0_of_none Cat K leg hE (by intros; simp) (by intros; simp)).symm
  · simp only [ite_true]
    exact cupKKP_run Cat CP K leg recP tab true i x hE
  · simp
    exact juxtKKP_run Cat K leg recP offP tab true i x bodyP hE hdata.1 hdata.2.1 hdata.2.2 htab.1 htab.2
  · simp
    exact placeKKP_run Cat CP K leg recP lensI offP gapP tracesP tab true i x hl hg hE hdata.1 hdata.2.1 hdata.2.2 htab
  · simp
    exact rotateKKP_run Cat CP K leg recP offP tab true i x rotItemsP hE hdata.1 hdata.2 htab
  · simp
    exact closeKKP_run Cat K leg recP offP tab true i x hE hdata htab
  · simp
    exact applyKKP_run Cat K leg recP offP tab true i x hE hdata htab.2
  · simp
    exact scalarKKP_run Cat K leg recP offP tab true i x hE hdata htab
  · simp [constant_run]
    exact (Record.keys0_of_none Cat K leg hE (by intros; simp) (by intros; simp)).symm
  · simp [constant_run]
    exact (Record.keys0_of_none Cat K leg hE (by intros; simp) (by intros; simp)).symm
  · simp
    exact detKKP_run Cat CP K leg recP lensI gapP detSrcP cntP lcP tab true i x C e hE hl hg hdata hb hcnt hlc
      (hfits t w)
  · simp
    exact mtensorKKP_run Cat K leg recP offP tab true i x bodyP hE hdata.1 hdata.2.1 hdata.2.2 htab.1 htab.2
  · simp
    exact mcompKKP_run Cat K leg recP offP tab true i x mcompP hE hdata.1 hdata.2.1 hdata.2.2 htab.1 htab.2
  · simp
    exact bendKKP_run Cat K leg recP offP tab true i x hE hdata htab
  · simp [constant_run]
    exact (Record.keys0_of_none Cat K leg hE (by intros; simp) (by intros; simp)).symm
  · simp
    exact rotMapKKP_run Cat CP K leg recP offP tab true i x rotMapP hE hdata.1 hdata.2 htab.2.2

end SymPlGH.Paper.Section14Composite
