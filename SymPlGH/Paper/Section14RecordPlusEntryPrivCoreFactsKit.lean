module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivEvalShapeKit
public import SymPlGH.Paper.Section14RecordPlusEntryPrivIslandProbeWords
public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkIslPForms
public import SymPlGH.Even.Direct.Route.RouteClosureInput
public import SymPlGH.Even.Direct.Route.RouteFlowParts

/-!
# The facts of the island cores reached by the private walk at the kit

A property of the outermost island cores of an expression (`CExpr.IslandsHold`) holds at every island core reached by
the walk from the root (`IslandsHold.walk`, `IslandsHold.at`); the leaves outside the cores and the cores give it
(`islandsHold_of_leavesOut`). At the kit the closures of the island data read one letter (`plusIslandTableI_close_input`),
the strips of a kit island core read their outer words (`islandStripWords_aux`), and every island core reached by the
walk of the evaluation expression of a covered record has the facts of the cores of the walk (`kit_coreFactsL`): one
input letter, the enlarged form with independent leg addresses, and the outer words of the probe evaluator.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record
  SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner SymPlGH.Paper.Section14RecordKit

section Generic

variable {n : ℕ} {S : CouponSignature n} (island : CExpr S → Bool) (P : CExpr S → Prop)

/-- **A property of the outermost island cores of an expression**: a composite passing the island test has it, the
arms of the other composites and the factors of the tensor products have the outermost cores with it. -/
def CExpr.IslandsHold : CExpr S → Prop
  | .comp f g => if island (.comp f g) = true then P (.comp f g) else CExpr.IslandsHold f ∧ CExpr.IslandsHold g
  | .tensor f g => CExpr.IslandsHold f ∧ CExpr.IslandsHold g
  | _ => True

variable {island P}

/-- **Every node reached by the walk from the root has its outermost island cores with the property.** -/
theorem CExpr.IslandsHold.walk (carries : Fin S.coupons → Bool) {c c' : CExpr S} (h : CExpr.IslandsHold island P c)
    (hw : RouteWalkNode carries island c c') : CExpr.IslandsHold island P c' := by
  induction hw with
  | root => exact h
  | @compL f g _ hc ih =>
      have hi : island (.comp f g) = false := by
        cases h1 : island (.comp f g) with
        | false => rfl
        | true => rw [h1] at hc; cases hc
      unfold CExpr.IslandsHold at ih
      simp only [hi, Bool.false_eq_true, ↓reduceIte] at ih
      exact ih.1
  | @compR f g _ hc ih =>
      have hi : island (.comp f g) = false := by
        cases h1 : island (.comp f g) with
        | false => rfl
        | true => rw [h1] at hc; cases hc
      unfold CExpr.IslandsHold at ih
      simp only [hi, Bool.false_eq_true, ↓reduceIte] at ih
      exact ih.2
  | tensorL _ ih => exact ih.1
  | tensorR _ ih => exact ih.2

/-- **An island core whose outermost island cores have the property has it**, when only composites pass the island
test. -/
theorem CExpr.IslandsHold.at (hhead : ∀ J, island J = true → ∃ f g, J = .comp f g) {c : CExpr S}
    (h : CExpr.IslandsHold island P c) (hi : island c = true) : P c := by
  obtain ⟨f, g, rfl⟩ := hhead c hi
  unfold CExpr.IslandsHold at h
  simp only [hi, ↓reduceIte] at h
  exact h

variable {Lf Core : CExpr S → Prop} (closeL : ℕ → Bool)

/-- **The outermost island cores of an expression with its leaves outside the cores and its cores have a property of
the cores**, when no table outside the cores carries a closure label. -/
theorem islandsHold_of_leavesOut (hLt : ∀ l a b, Lf (.table l a b) → closeL l = false) (hC : ∀ s, Core s → P s) :
    ∀ c : CExpr S, LeavesOut (isIslandC closeL) Lf Core c → CExpr.IslandsHold (isIslandC closeL) P c
  | .comp f g, h => by
      by_cases hi : isIslandC closeL (.comp f g) = true
      · rcases h with ⟨-, hc⟩ | ⟨hf, -⟩
        · unfold CExpr.IslandsHold
          simp only [hi, ↓reduceIte]
          exact hC _ hc
        · obtain ⟨l, a, b, rfl, hl⟩ := isIslandC_comp_table hi
          rw [hLt l a b hf] at hl
          cases hl
      · rcases h with ⟨h1, -⟩ | ⟨hf, hg⟩
        · exact absurd h1 hi
        · unfold CExpr.IslandsHold
          simp only [hi, Bool.false_eq_true, ↓reduceIte]
          exact ⟨islandsHold_of_leavesOut hLt hC f hf, islandsHold_of_leavesOut hLt hC g hg⟩
  | .tensor f g, h => ⟨islandsHold_of_leavesOut hLt hC f h.1, islandsHold_of_leavesOut hLt hC g h.2⟩
  | .occ _, _ | .read _, _ | .select _, _ | .identity _, _ | .cup _, _ | .cap _, _ | .table _ _ _, _ => trivial

end Generic

section Lists

variable {n : ℕ} {S : CouponSignature n} (leafP : Letter → ℕ × Bool) (A : Letter) (Zw : ℕ → Word)
  (m : ℕ) (g₀ : GPTree) (empty : ℕ × Bool) (labCl labCu labDp labSl labDl : ℕ) (dec : ℕ → Option (Fin S.coupons))
  (W : WordProgram) (word : ℕ → Word) (lab : ℕ → ℕ)

/-- **The strips of an island core written after a program read their outer words**, at the written word of every
strip, when the written words are the words of the port lists. -/
theorem islandStripWords_aux
    (hW : ∀ k ξ, (islandPortLists leafP A Zw g₀)[k]? = some ξ →
      W.word (islandAddr leafP A Zw m g₀ k) = SymPlGH.Record.Direct.crossWord word ξ) :
    ∀ (t : GPTree) (k : ℕ), (∀ j ξ, (islandLists leafP A Zw t)[j]? = some ξ →
        (islandLists leafP A Zw g₀)[k + j]? = some ξ) →
      islandStripWords W (islandPortsAt leafP A Zw m g₀ empty labCl labCu labDp labSl labDl dec)
        (t.toG word lab Zw) k
  | .unit, _, _ => trivial
  | .prod a b, k, hsub => by
      refine ⟨islandStripWords_aux hW a k (fun j ξ h => ?_), ?_⟩
      · refine hsub j ξ ?_
        simp only [islandLists]
        rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp h).1]
        exact h
      · rw [GPTree.islandWords_toG]
        refine islandStripWords_aux hW b (k + a.islandWords) (fun j ξ h => ?_)
        have h' := hsub (a.islandWords + j) ξ (by
          simp only [islandLists]
          rw [List.getElem?_append_right (by rw [length_islandLists]; omega), length_islandLists]
          simpa using h)
        rwa [← Nat.add_assoc] at h'
  | .strip y c, k, hsub => by
      have hP : ∀ j ξ, (islandLists leafP A Zw (.strip y c))[j]? = some ξ →
          W.word (islandAddr leafP A Zw m g₀ (3 + (k + j))) = SymPlGH.Record.Direct.crossWord word ξ := by
        intro j ξ h
        refine hW _ _ ?_
        unfold islandPortLists
        rw [List.getElem?_append_right (by simp)]
        simpa using hsub j ξ h
      have h0 := hP 0 [y] (by simp [islandLists])
      have h1 := hP 1 [(y.1, !y.2)] (by simp [islandLists])
      have h2 := hP 2 ([y] ++ (legPorts leafP A ++ [(y.1, !y.2)])) (by simp [islandLists])
      have hl := hW 1 (legPorts leafP A) (by simp [islandPortLists])
      refine ⟨⟨?_, ?_⟩, islandStripWords_aux hW c (k + 3) (fun j ξ h => ?_)⟩
      · show W.word (islandAddr leafP A Zw m g₀ (3 + (k + 2))) = W.word (islandAddr leafP A Zw m g₀ (3 + k)) ++
          (W.word (islandAddr leafP A Zw m g₀ 1) ++ W.word (islandAddr leafP A Zw m g₀ (3 + (k + 1))))
        rw [h2, hl, h1, show 3 + k = 3 + (k + 0) by rfl, h0]
        simp [SymPlGH.Record.Direct.crossWord, List.flatMap_append]
      · show (W.word (islandAddr leafP A Zw m g₀ (3 + k))).length =
          (W.word (islandAddr leafP A Zw m g₀ (3 + (k + 1)))).length
        rw [h1, show 3 + k = 3 + (k + 0) by rfl, h0]
        simp only [SymPlGH.Record.Direct.crossWord, List.flatMap_cons, List.flatMap_nil, List.append_nil,
          SymPlGH.Record.Direct.portWord]
        cases y.2 <;> simp [length_dualWord]
      · have h' := hsub (3 + j) ξ (by
          simp only [islandLists]
          rw [List.getElem?_append_right (by simp)]
          simpa using h)
        rwa [show k + (3 + j) = k + 3 + j by omega] at h'
  | .dec _, _, _ => trivial

/-- **The strips of an island core written after a program read their outer words** when the written words are the
words of the port lists. -/
theorem islandStripWords_of_lists
    (hW : ∀ k ξ, (islandPortLists leafP A Zw g₀)[k]? = some ξ →
      W.word (islandAddr leafP A Zw m g₀ k) = SymPlGH.Record.Direct.crossWord word ξ) :
    islandStripWords W (islandPortsAt leafP A Zw m g₀ empty labCl labCu labDp labSl labDl dec)
      (g₀.toG word lab Zw) 0 :=
  islandStripWords_aux leafP A Zw m g₀ empty labCl labCu labDp labSl labDl dec W word lab hW g₀ 0
    (fun j ξ h => by simpa using h)

end Lists

section Kit

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  (B : KitBlocks X) (V : KitBanks B) (K : RecordKit)

set_option hygiene false in
local notation "𝐂𝐚𝐭" => plusCatalogue X B V
set_option hygiene false in
local notation "𝐄𝐯" => kitEvalData X B V
set_option hygiene false in
local notation "𝐑" => routeTyping X
set_option hygiene false in
local notation "𝐱" => kitExtra X B V
set_option hygiene false in
local notation "𝕋" => routeTable X (routeTyping X)
set_option hygiene false in
local notation "𝐤" => routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel
set_option hygiene false in
local notation "𝐗" => datumExpansionAt (plusLo X (routeTyping X) (kitExtra X B V))
  ((plusCore X (routeTyping X) (kitExtra X B V)).lo_dual_datum (f := rangeSection (routeLetters X).K)
    (conj := starRingEnd (routeLetters X).K.K)) (routeRail X) (plusIslandTableI X B V)
set_option hygiene false in
/-- The evaluation expression of the record. -/
local notation "𝐜𝐄" => (Record.evalWithG 𝐂𝐚𝐭 𝐄𝐯 K ((𝐂𝐚𝐭).stdLegS r.program sel starts) r).2

/-- **The closure labels of the island data of `D⁺` read one letter**: a closure entry reads the one letter of the
string of a bank wire. -/
theorem plusIslandTableI_close_input {l : ℕ} {u v : Word}
    {e : OExpr (plusRD X 𝐑 𝐱).signature (u.map (plusLo X 𝐑 𝐱)) (v.map (plusLo X 𝐑 𝐱))}
    (hl : coreCloseL 𝐤 l = true) (he : plusIslandTableI X B V l u v = some e) : u.length = 1 := by
  have hne : l ≠ plusTrLabel X 𝐑 := by
    rintro rfl
    unfold coreCloseL at hl
    rw [plusTrLabel_coreOf X] at hl
    cases hl
  rw [show plusIslandTableI X B V l u v = kitIslandTableI X B V l u v from
    plusEvalTableT_ne X 𝐑 𝐱 _ hne u v] at he
  rcases kitIslandTableI_cases X B V he with ⟨s, b, hb, -, huv⟩ | ⟨k, e₀, hk, hncl, -, -⟩
  · obtain ⟨rfl, -⟩ := Prod.mk.inj huv
    rw [V.bankWord s b hb]
    rfl
  · unfold coreCloseL at hl
    rw [hk] at hl
    cases k with
    | cl s ch => exact absurd rfl (hncl s ch)
    | _ => cases hl

/-- **Every island core reached by the private walk of the evaluation expression of a covered record at the kit has
the facts of the cores of the walk**: one input letter, the enlarged form with
independent leg addresses, and the outer words of the probe evaluator, on a word program extending the program of the
evaluation, the record with old flattened words, legs in its program and listed readouts of the sides. -/
theorem kit_coreFactsL (NT : NodeTables (plusRD X 𝐑 𝐱).signature) (r : Record) (hcov : r.Covered 𝐂𝐚𝐭 K)
    (hold : PlusCatalogue.OldWords 𝐂𝐚𝐭 r.program)
    (hin : ∀ j l, r.exprLegs K j = some l → ∀ it ∈ l.1 ++ l.2, it.InProgram r.program)
    (sel starts : ℕ → ℕ → ℕ → Bool) (ws' : WordProgram) (hws : ∃ m, ws' = Record.evalProgram 𝐂𝐚𝐭 𝐄𝐯 K r ++ m) :
    ∀ c', RouteWalkNode (fun _ => false) (isIslandC (coreCloseL 𝐤)) 𝐜𝐄 c' →
      IsEvalLeaf (fun _ => false) (isIslandC (coreCloseL 𝐤)) c' →
        CoreFactsL 𝐗 ws' (isIslandC (coreCloseL 𝐤)) (coreCloseL 𝐤) (coreLocalL 𝐤) (coreStripL 𝐤) (coreLeafL 𝐤)
          c' := by
  have hpre := kit_portWord_pre X B V K r ws' hws
  have hCu : ∀ s, coreLocalL 𝐤 ((𝐄𝐯).labCu s) = true := fun s => by
    show coreLocalL (𝐤) (coreLabel (𝕋) (𝕋).islandLabel (.cu s)) = true
    unfold coreLocalL
    rw [routeCoreOf_coreLabel (routeCoreNodup X (routeTyping X)) (by cases s <;> simp [coreKinds])]
  have hDp : ∀ s, coreLocalL 𝐤 ((𝐄𝐯).labDp s) = true := fun s => by
    show coreLocalL (𝐤) (coreLabel (𝕋) (𝕋).islandLabel (.dp s)) = true
    unfold coreLocalL
    rw [routeCoreOf_coreLabel (routeCoreNodup X (routeTyping X)) (by cases s <;> simp [coreKinds])]
  have hSl : ∀ s, coreStripL 𝐤 ((𝐄𝐯).labSl s) = true := fun s => by
    show coreStripL (𝐤) (coreLabel (𝕋) (𝕋).islandLabel (.sl s)) = true
    unfold coreStripL
    rw [routeCoreOf_coreLabel (routeCoreNodup X (routeTyping X)) (by cases s <;> simp [coreKinds])]
  have hDl : ∀ s, coreLeafL 𝐤 ((𝐄𝐯).labDl s) = true := fun s => by
    show coreLeafL (𝐤) (coreLabel (𝕋) (𝕋).islandLabel (.dl s)) = true
    unfold coreLeafL
    rw [routeCoreOf_coreLabel (routeCoreNodup X (routeTyping X)) (by cases s <;> simp [coreKinds])]
  have hclTr : coreCloseL 𝐤 (plusTrLabel X 𝐑) = false := by
    unfold coreCloseL
    rw [plusTrLabel_coreOf X]
  have hLO := leavesOut_privOutMem 𝐄𝐯 K r hcov ws' hpre (routeRail X) (routeRail_oldName X B V) hold
    (kitWiresOld X B V) hin (fun g => privTransLine
      ((plusCore X 𝐑 𝐱).lo_dual_datum (f := rangeSection (routeLetters X).K) (conj := starRingEnd (routeLetters X).K.K))
      ws' (plusTrLabel X 𝐑) (plusIslandC X B V NT) g)
    (fun a M N ha hM => privTransLine_transAddr X B V (plusIslandC X B V NT)
      (plusEvalTableT_htr X 𝐑 𝐱 (kitIslandTableI X B V)) r ws' hpre a M N ha hM)
    _ (one_le_couponArity_kit X B V) (kit_fixed_le X B V r.program) sel starts
    (island := isIslandC (coreCloseL 𝐤))
    (Core := fun J => (∀ {E : Σ u v, OExpr (plusRD X 𝐑 𝐱).signature u v} {ps : List ℕ},
        CExpr.expandVars 𝐗 ws' J = some (E, ps) → E.1.length = 1) ∧
      IslandCoreCK (coreCloseL 𝐤) (coreLocalL 𝐤) (coreStripL 𝐤) (coreLeafL 𝐤) J ∧
      ProbeWords ws' (isLocalC (coreCloseL 𝐤) (coreLocalL 𝐤)) (isStripC (coreStripL 𝐤)) J)
    (fun i t w sg core hi hsg hcr => by
      have hCl : coreCloseL 𝐤 ((𝐄𝐯).labCl sg.1 sg.2.1) = true :=
        kitDetached_closeL X B V NT K r hcov t w sg (List.mem_of_getElem? hi) hsg
      have hisl := isIslandC_islandCore _ (coreCloseL 𝐤) hCl hcr
      refine ⟨hisl, fun hE => expandVars_input_island (fun l u v e hl he => plusIslandTableI_close_input X B V hl he)
        hisl hE, islandCore_islandCoreCK _ _ _ _ _ hCl (hCu sg.1) (hDp sg.1) (fun _ => hSl sg.1) (fun _ => hDl sg.1)
        hcr, ?_⟩
      have hsd := coreStrip_disj 𝐤 _ (hSl sg.1)
      refine probeWords_islandCore (coreCloseL 𝐤) (coreLocalL 𝐤) (coreStripL 𝐤) hCl (hCu sg.1)
        (by
          show (coreCloseL 𝐤 ((𝐄𝐯).labDp sg.1) || coreLocalL 𝐤 ((𝐄𝐯).labDp sg.1)) = true
          rw [hDp sg.1, Bool.or_true])
        (fun _ => by
          show (coreCloseL 𝐤 ((𝐄𝐯).labSl sg.1) || coreLocalL 𝐤 ((𝐄𝐯).labSl sg.1)) = false
          rw [hsd.1, hsd.2]; rfl) (fun _ => hSl sg.1)
        (islandStripWords_of_lists _ _ _ _ _ _ _ _ _ _ _ _ ws' _ _
          (kit_word_islandAddr X B V K r ws' hws i t w sg hi hsg)) hcr)
  have HI := islandsHold_of_leavesOut (coreCloseL 𝐤) (fun l a b h => by rw [(h.1 l a b rfl).1]; exact hclTr)
    (fun s h => h) _ hLO
  intro c' hw _ hi
  refine (HI.walk _ hw).at (fun J hJ => ?_) hi
  cases J with
  | comp f g => exact ⟨f, g, rfl⟩
  | _ => simp [isIslandC] at hJ

end Kit

end SymPlGH.Paper.Section14Record
