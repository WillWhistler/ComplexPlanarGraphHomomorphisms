module

public import SymPlGH.Problem.Paid.PaidDiamondSampleQuery

/-!
# Keep all companions in the numbered diamond query

The sample keeps its two original edge labels at a fixed prefix.
Every other host label uses its original single-edge template in
the remaining slots. The resulting enlarged alphabet consists
only of aliases into the prior typed roster.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open PlanarCounting.Statement (ExactFieldPresentation)
open PlanarHom.Complexity PlanarHom.Complexity.MixedCode
open PlanarHom.FixedGadgetNetwork PlanarHom.EdgeSubstitution PlanarHom.TypedGadgetAppend
open PlanarHom.PrescribedDomains PlanarHom.HomogeneousSourceOrientation PlanarHom.FiniteLanguageAliases
open SymPlGH.TypedPendant
open scoped Classical Matrix

private theorem valid_two_label_prefix {b u : ℕ} {g : MixedCode} (h : g.Valid 2 u) :
    g.Valid (2+b) u :=
  ⟨fun e member => ⟨(h.1 e member).1,(h.1 e member).2.1,(h.1 e member).2.2.trans_le (Nat.le_add_right _ _)⟩,h.2⟩

private theorem typing_two_label_prefix {b u : ℕ} {t : Template} {tag : ℕ → Fin 2}
    {B : Fin 2 → Fin 2 → Fin 2 → Prop} {T : Fin u → Fin 2 → Prop}
    (old : MarkedTemplateTyping B T t tag) (later : Fin b → Fin 2 → Fin 2 → Prop) :
    MarkedTemplateTyping (Fin.addCases B later) T t tag := by
  refine ⟨valid_two_label_prefix old.valid,old.reserved,?_,old.marks⟩
  intro e member
  change Fin.addCases B later (Fin.castAdd b ⟨e.2.2,(old.valid.1 e member).2.2⟩)
    (tag e.1) (tag e.2.1)
  rw [Fin.addCases_left]
  exact old.edges e member

private theorem interaction_two_label_prefix {C K : Type} [Fintype C] [CommSemiring K] {b u : ℕ}
    (t : Template) (valid : t.code.Valid 2 u)
    (M : Fin 2 → Matrix C C K) (rest : Fin b → Matrix C C K) (U : Fin u → C → K) :
    templateInteraction t (Fin.addCases M rest) U = templateInteraction t M U := by
  funext x y
  unfold templateInteraction templateSignature
  apply Finset.sum_congr rfl
  intro eta _
  let σ := mergeColor (fun i : Fin t.boundary => if i.val = 0 then x else y) eta
  have values : t.code.edges.map (binaryValue t.code.vertices (2+b) (Fin.addCases M rest) σ) =
      t.code.edges.map (binaryValue t.code.vertices 2 M σ) := by
    apply List.map_congr_left
    intro e member
    have h := valid.1 e member
    have h' := (valid_two_label_prefix (b := b) valid).1 e member
    simp only [MixedCode.binaryValue,dite_eq_left h',dite_eq_left h]
    change Fin.addCases (motive := fun _ => Matrix C C K) M rest (Fin.castAdd b ⟨e.2.2,h.2.2⟩) _ _ = _
    rw [Fin.addCases_left]
  change (t.code.edges.map (binaryValue t.code.vertices (2+b) (Fin.addCases M rest) σ)).prod * _ =
    (t.code.edges.map (binaryValue t.code.vertices 2 M σ)).prod * _
  rw [values]

/-- The old occurrence roster in its original order, using the
reserved first two labels for the numbered annulus only. -/
def diamondCompanionTemplates (b : ℕ) : List Template :=
  List.ofFn fun i : Fin b => identityTemplate (Fin.natAdd 2 i)

private def markedDiamondCompanionBank (b u period : ℕ) (tag : Fin 2) (depth : ℕ) : List Template :=
  diamondCompanionTemplates b ++ [paidMarkedDiamondSample u period tag depth]

/-- Only the last label is replaced by the sampled chord; all
other occurrences refer to their original companion. -/
def paidMarkedDiamondCompanionSample (b u period : ℕ) (tag : Fin 2) (depth : ℕ) (g : MixedCode) : MixedCode :=
  normalizeMarkedBody u (numberedDoubleDiamondSample period u tag (identityTemplate (1 : Fin 2)).code
    (diamondCompanionTemplates b) depth g)

/-- The uniform depth compiler works with the full fixed roster. -/
theorem fp_paidMarkedDiamondCompanionSample (b u period : ℕ) (positive : 0 < period) (tag : Fin 2) :
    FP PlanarHom.GraphInterpolationQueries.inputEncoding encoding
      (fun pair => paidMarkedDiamondCompanionSample b u period tag pair.1 pair.2) :=
  (fp_numberedDoubleDiamondSample_palette (b := 1) period u tag (identityTemplate (1 : Fin 2)).code
    (diamondCompanionTemplates b) positive (by decide) (ofColoredTwoTerminal_valid _ _)).comp
    (fp_normalizeMarkedBody u)

private theorem markedDiamondCompanionBank_boundary {b u period : ℕ} {tag : Fin 2} {depth : ℕ}
    (t : Template) (mem : t ∈ markedDiamondCompanionBank b u period tag depth) : t.boundary = 2 := by
  rcases List.mem_append.mp mem with old | sample
  · obtain ⟨i,rfl⟩ := List.mem_ofFn.mp old
    rfl
  · obtain rfl := List.mem_singleton.mp sample
    rfl

private theorem markedDiamondCompanionBank_valid {b u period : ℕ} {tag : Fin 2} {depth : ℕ} (positive : 0 < period)
    (T : Fin u → Fin 2 → Prop) (t : Template) (mem : t ∈ markedDiamondCompanionBank b u period tag depth) :
        t.code.Valid (2+b) (u+2) := by
  rcases List.mem_append.mp mem with old | sample
  · obtain ⟨i,rfl⟩ := List.mem_ofFn.mp old
    exact ofColoredTwoTerminal_valid _ _
  · obtain rfl := List.mem_singleton.mp sample
    obtain ⟨_,typed,_,_,_,_⟩ := paidMarkedDiamondSample_placed T period positive tag depth
    exact valid_two_label_prefix typed.valid

private theorem markedDiamondCompanionBank_getOld (b u period : ℕ) (tag : Fin 2) (depth : ℕ) (i : Fin b) :
    (markedDiamondCompanionBank b u period tag
        depth)[i.val]'(by simp [markedDiamondCompanionBank, diamondCompanionTemplates]) =
      identityTemplate (Fin.natAdd 2 i) := by
  unfold markedDiamondCompanionBank
  rw [List.getElem_append_left (by simp [diamondCompanionTemplates])]
  simp only [diamondCompanionTemplates,List.getElem_ofFn]

private theorem markedDiamondCompanionBank_getLast (b u period : ℕ) (tag : Fin 2) (depth : ℕ) :
    (markedDiamondCompanionBank b u period tag
        depth)[b]'(by simp [markedDiamondCompanionBank, diamondCompanionTemplates]) =
      paidMarkedDiamondSample u period tag depth := by
  simp [markedDiamondCompanionBank,diamondCompanionTemplates,List.getElem_append_right]

/-- Each enlarged sample is admitted by the earlier labels, with
all ordinary companion endpoint policies preserved. -/
theorem paidMarkedDiamondCompanionSample_encoded {b u : ℕ} (B : Fin b → Fin 2 → Fin 2 → Prop) (T : Fin u → Fin 2 → Prop)
    (period : ℕ) (positive : 0 < period) (tag : Fin 2) (depth : ℕ) (g : MixedCode)
    (legal : EncodedGraph (appendOne B (fun s t => s = tag ∧ t = tag)) T g) :
    EncodedGraph (Fin.addCases (PaidDiamondPolicy tag) B) T
      (paidMarkedDiamondCompanionSample b u period tag depth g) := by
  let templates := markedDiamondCompanionBank b u period tag depth
  have count : templates.length = b+1 := by simp [templates,markedDiamondCompanionBank,diamondCompanionTemplates]
  let policy : Fin (2+b) → Fin 2 → Fin 2 → Prop := Fin.addCases (PaidDiamondPolicy tag) B
  let source : Fin (b+1) → Fin 2 → Fin 2 → Prop := appendOne B (fun s t => s = tag ∧ t = tag)
  have planar (t : Template) (mem : t ∈ templates) : PlanarHom.TwoTerminal.PlanarEdgeGadget
      (t.edgeGadget (markedDiamondCompanionBank_boundary t mem)
          (markedDiamondCompanionBank_valid positive T t mem)) := by
    rcases List.mem_append.mp mem with old | sample
    · obtain ⟨i,rfl⟩ := List.mem_ofFn.mp old
      exact ofColoredTwoTerminal_planar _ _ singleFinEdge_planar
    · obtain rfl := List.mem_singleton.mp sample
      obtain ⟨_,_,_,_,_,plane⟩ := paidMarkedDiamondSample_placed T period positive tag depth
      exact plane
  have family (i : Fin templates.length) (x y : Fin 2) (allow : source (Fin.cast count i) x y) :
      ∃ τ, MarkedTemplateTyping policy T (templates.get i) τ ∧ τ 0 = x ∧ τ 1 = y := by
    let varies := fun j : Fin (b+1) => ∀ i : Fin templates.length, Fin.cast count i = j → source j x y →
      ∃ τ, MarkedTemplateTyping policy T (templates.get i) τ ∧ τ 0 = x ∧ τ 1 = y
    refine Fin.lastCases (motive := varies) ?_ ?_ (Fin.cast count i) i rfl allow
    · intro i hi allow
      have same : i = Fin.cast count.symm (Fin.last b) := Fin.ext (congrArg (fun k : Fin (b+1) => k.val) hi)
      have picked : templates.get i = paidMarkedDiamondSample u period tag depth := by
        rw [same]
        exact markedDiamondCompanionBank_getLast b u period tag depth
      rw [picked]
      obtain ⟨τ,typed,_,left,right,_⟩ := paidMarkedDiamondSample_placed T period positive tag depth
      have shore : x = tag ∧ y = tag := by simpa only [source,appendOne_aux] using allow
      exact ⟨τ,typing_two_label_prefix typed B,left.trans shore.1.symm,right.trans shore.2.symm⟩
    · intro j i hi allow
      have same : i = Fin.cast count.symm j.castSucc := Fin.ext (congrArg (fun k : Fin (b+1) => k.val) hi)
      have picked : templates.get i = identityTemplate (Fin.natAdd 2 j) := by
        rw [same]
        exact markedDiamondCompanionBank_getOld b u period tag depth j
      rw [picked]
      have old : B j x y := by simpa only [source,show j.castSucc = j.castAdd 1 from Fin.ext rfl,appendOne_old] using allow
      have allowed : policy (Fin.natAdd 2 j) x y := by simpa only [policy,Fin.addCases_right] using old
      obtain ⟨τ,raw,left,right⟩ := identityTemplate_typed (ut := u) policy (Fin.natAdd 2 j) x y allowed
      exact ⟨τ,⟨ofColoredTwoTerminal_valid _ _,by simp [identityTemplate,ofColoredTwoTerminal,ofColoredFinGraph],
        raw.edges,by simp [identityTemplate,ofColoredTwoTerminal,ofColoredFinGraph]⟩,left,right⟩
  have fit : EncodedGraph (fun i => source (Fin.cast count i)) T g := by
    obtain ⟨raw,valid,δ,typed,plane,decode⟩ := legal
    have valid' : raw.Valid templates.length u := count.symm ▸ valid
    exact ⟨raw,valid',δ,⟨typed.1,typed.2⟩,plane,decode⟩
  exact substituteMarked_encodedGraph templates (fun i => source (Fin.cast count i))
    (markedDiamondCompanionBank_valid positive T) markedDiamondCompanionBank_boundary planar family fit

/-- The enlarged compiled sample agrees with the original host
whose last table is the current depth sample. The unused prefix
in an ordinary companion does not change its local value. -/
theorem paidMarkedDiamondCompanionSample_value {b u : ℕ} {C K : Type} [Fintype C] [Field K] [Algebra ℚ K]
    (B : Fin b → Fin 2 → Fin 2 → Prop) (T : Fin u → Fin 2 → Prop) (period : ℕ) (positive : 0 < period) (tag : Fin 2)
    (depth : ℕ) (g : MixedCode)
    (legal : EncodedGraph (appendOne B (fun s t => s = tag ∧ t = tag)) T g)
    (M : Fin 2 → Matrix C C K) (N : Fin b → Matrix C C K) (U₀ : Fin u → C → K) (D : Fin 2 → Set C) :
    let U := extendedUnaries U₀ D
    totalEvaluation (Fin.addCases (motive := fun _ => Matrix C C K) M N) U (fun _ => 1)
      (paidMarkedDiamondCompanionSample b u period tag depth g) =
      totalEvaluation (appendOne N (templateInteraction (paidMarkedDiamondSample u period tag depth) M U)) U
          (fun _ => 1) g := by
  let U := extendedUnaries U₀ D
  let templates := markedDiamondCompanionBank b u period tag depth
  let palette : Fin (2+b) → Matrix C C K := Fin.addCases M N
  have count : templates.length = b+1 := by simp [templates,markedDiamondCompanionBank,diamondCompanionTemplates]
  have valid : g.Valid templates.length (u+2) := count.symm ▸ (legal.planarValid _ _).1
  have sampled := ((paidMarkedDiamondCompanionSample_encoded B T period positive tag depth g legal).planarValid _ _).1
  have raw := substitute_valid templates (markedDiamondCompanionBank_valid positive
      T) markedDiamondCompanionBank_boundary g valid
  have original : g.Valid (b+1) (u+2) := count ▸ valid
  dsimp only
  rw [totalEvaluation_valid _ _ _ _ sampled,totalEvaluation_valid _ _ _ _ original]
  change (normalizeMarkedBody u (substitute templates g)).evaluate sampled palette U (fun _ => 1) = _
  rw [normalizeMarkedBody_evaluate _ _ raw sampled, evaluate_substitute templates
      (markedDiamondCompanionBank_valid positive T)
    markedDiamondCompanionBank_boundary g valid]
  have labels : ∀ i : Fin templates.length, interactions templates palette U i =
      appendOne N (templateInteraction (paidMarkedDiamondSample u period tag depth) M U) (Fin.cast count i) := by
    intro i
    let varies := fun j : Fin (b+1) => ∀ i : Fin templates.length, Fin.cast count i = j →
      interactions templates palette U i = appendOne N
          (templateInteraction (paidMarkedDiamondSample u period tag depth) M U) j
    refine Fin.lastCases (motive := varies) ?_ ?_ (Fin.cast count i) i rfl
    · intro j hj
      have same : j = Fin.cast count.symm (Fin.last b) := Fin.ext (congrArg (fun k : Fin (b+1) => k.val) hj)
      have picked : templates.get j = paidMarkedDiamondSample u period tag depth := by
        rw [same]
        exact markedDiamondCompanionBank_getLast b u period tag depth
      rw [interactions,picked,appendOne_aux]
      have tValid : (paidMarkedDiamondSample u period tag depth).code.Valid 2 (u+2) := by
        obtain ⟨_,typed,_,_,_,_⟩ := paidMarkedDiamondSample_placed T period positive tag depth
        exact typed.valid
      exact interaction_two_label_prefix _ tValid M N U
    · intro i j hj
      have same : j = Fin.cast count.symm i.castSucc := Fin.ext (congrArg (fun k : Fin (b+1) => k.val) hj)
      have picked : templates.get j = identityTemplate (Fin.natAdd 2 i) := by
        rw [same]
        exact markedDiamondCompanionBank_getOld b u period tag depth i
      rw [interactions,picked,show i.castSucc = i.castAdd 1 from Fin.ext rfl,appendOne_old,identityTemplate_signature]
      exact Fin.addCases_right i
  unfold evaluate
  apply Finset.sum_congr rfl
  intro sigma _
  congr 1
  simp only [Finset.prod_const_one,one_mul]
  apply congrArg List.prod
  apply List.map_congr_left
  intro e mem
  simp only [MixedCode.binaryValue,dite_eq_left (valid.1 e mem),dite_eq_left (original.1 e mem)]
  exact congrFun (congrFun (labels ⟨e.2.2,(valid.1 e mem).2.2⟩) _) _


namespace TwinPhaseCompletionData.PaidNativeSchurBinary

variable {F : ExactFieldPresentation} {l r c d : ℕ} {D : TwinPhaseCompletionData F l r c d}
variable {tag : Fin 2} {A : Matrix (Fin (l+r)) (Fin (l+r)) F.K}

/-- The fixed prefix is an alias into the original paid language,
whose remaining labels have the unchanged tables and policies. -/
def markedDiamondCompanionBaseQuery {u : ℕ} (Q : D.PaidNativeSchurBinary tag tag A)
    (U : Fin u → Fin (l+r) → F.K) (T : Fin u → Fin 2 → Prop)
    (paid : DomainProductQuery F.planarHomBasis Q.tables U (fun _ => 1) (crossDomains l r)
      Q.policy T SymPlGH.GHStatement.publicInputBits.toFinEncoding
      (numberFieldEncoding F.planarHomBasis).toFinEncoding
      (SymPlGH.GHStatement.value D.originalPresentation.symmetricBlockPresentation)) :
    DomainProductQuery F.planarHomBasis
      (Fin.addCases (motive := fun _ => Matrix (Fin (l+r)) (Fin (l+r)) F.K) ![D.nativeTable,A] Q.tables)
      U (fun _ => 1) (crossDomains l r)
      (Fin.addCases (PaidDiamondPolicy tag) Q.policy) T SymPlGH.GHStatement.publicInputBits.toFinEncoding
      (numberFieldEncoding F.planarHomBasis).toFinEncoding
          (SymPlGH.GHStatement.value D.originalPresentation.symmetricBlockPresentation) := by
  let copy : Fin (2+Q.count) → Fin Q.count := Fin.addCases ![Q.original,Q.selected] id
  let placed : Fin (2+Q.count) → Fin 2 → Fin 2 → Prop := Fin.addCases (PaidDiamondPolicy tag) Q.policy
  let write := domainBinaryRelabelStructuredFiniteQuery F.planarHomBasis copy Q.tables
    U (fun _ => 1) (crossDomains l r) placed Q.policy T (by
      intro k x y legal
      refine Fin.addCases (fun i => ?_) (fun i => ?_) k legal
      · simp only [placed,copy,Fin.addCases_left]
        fin_cases i
        · intro atFirst
          change Q.policy Q.original x y
          rw [Q.originalPolicy]
          exact atFirst
        · intro atSecond
          obtain ⟨rfl,rfl⟩ : x = tag ∧ y = tag := atSecond
          exact Q.placed
      · simp only [placed,copy,Fin.addCases_right,id_eq,imp_self])
  have read : Q.tables ∘ copy = Fin.addCases (motive := fun _ => Matrix (Fin (l+r)) (Fin (l+r)) F.K)
      ![D.nativeTable,A] Q.tables := by
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp only [copy,Function.comp_apply,Fin.addCases_left]
      fin_cases j
      · exact Q.originalTable
      · exact Q.selectedTable
    · simp only [copy,Function.comp_apply,Fin.addCases_right,id_eq]
  rw [read] at write
  exact paid.comp write


end TwinPhaseCompletionData.PaidNativeSchurBinary

end SymPlGH.TwoSorted
