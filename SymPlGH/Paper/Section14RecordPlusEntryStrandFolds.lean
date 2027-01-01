module

public import SymPlGH.Paper.Section14RecordPlusEntryStrandStates

/-!
# The read crossings of `D⁺` are the transport reads of the strands (Section 14.10, Lemma 14.37)

The crossing of the forward colour of a side from the right with a word of names is the transport of the strand of
the side through the word at the family of the transports of `D⁺` (`crossWordR_foldI`), and the read crossing is its
transport read (`crossReadR_readI`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record
  SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  (R : RouteTyping) (ex : List PlusKey)

set_option hygiene false in
local notation "𝐍" => (routeKeyData X R).names
set_option hygiene false in
local notation "𝐬" => tablePerm D DL DR C X.fixed X.finite
set_option hygiene false in
local notation "𝐟" => rangeSection (routeLetters X).K
set_option hygiene false in
local notation "𝐜" => starRingEnd (routeLetters X).K.K


/-- **The coupon of the transport of a strand through a letter of the names is the crossing of its forward colour
from the right with the letter.** -/
theorem tpI_strand (s : Bool) (y : Letter) (hy : y.1 ∈ 𝐍) (h : PlusKey.cross s false true false y ∈ plusKeysAt X R ex)
    (M : ℕ) (hM : M = plusStrandName X R s) :
    tpI (plusTIdxS X R ex) 𝐟 𝐜 y M = keyCoupon X R ex (.cross s false true false y) h := by
  subst hM
  have key : ∀ (z : Letter) (h' : PlusKey.cross s false true false z ∈ plusKeysAt X R ex), z = y →
      plusKeyIdx X R ex (.cross s false true false z) h' = plusKeyIdx X R ex (.cross s false true false y) h := by
    intro z h' e
    subst e
    rfl
  show (plusCore X R ex).tableCoupon 𝐟 𝐜 (plusTIdxS X R ex y (plusStrandName X R s)) =
    (plusCore X R ex).tableCoupon 𝐟 𝐜 (plusKeyIdx X R ex (.cross s false true false y) h)
  rw [plusTIdxS_strand]
  exact congrArg _ (key _ _ (canonLetter_of_mem X R hy))

/-- **The letter transport of a strand is the crossing of its forward colour**, as expressions. -/
theorem heq_transportLeaf_strand (s : Bool) (y : Letter) (hy : y.1 ∈ 𝐍)
    (h : PlusKey.cross s false true false y ∈ plusKeysAt X R ex) (M : ℕ) (hM : M = plusStrandName X R s) :
    HEq (transportLeaf (plusCore X R ex).lo (fun M => (plusCore X R ex).lo (M, false)) (routeTr (routeKeyData X R))
        (tpI (plusTIdxS X R ex) 𝐟 𝐜) (tpI_input (plusTIdxS X R ex) (plusTIdxS_words X R ex) 𝐟 𝐜)
        (tpI_output (plusTIdxS X R ex) (plusTIdxS_words X R ex) 𝐟 𝐜) y M)
      (SymPlGH.Evaluation.Odd.Record.Expr.coupon (S := (plusRD X R ex).signature)
        (keyCoupon X R ex (.cross s false true false y) h)) := by
  refine (heq_transportLeaf_coupon (plusCore X R ex).lo (fun M => (plusCore X R ex).lo (M, false))
    (routeTr (routeKeyData X R)) (tpI (plusTIdxS X R ex) 𝐟 𝐜) (tpI_input (plusTIdxS X R ex) (plusTIdxS_words X R ex) 𝐟 𝐜)
    (tpI_output (plusTIdxS X R ex) (plusTIdxS_words X R ex) 𝐟 𝐜) y M).trans ?_
  rw [tpI_strand X R ex s y hy h M hM]
  exact HEq.rfl


/-! ## The crossings are the transports of the strands -/

/-- **The running current of a strand is the strand.** -/
theorem trW_strand (s : Bool) : ∀ Y : Word, trW (routeTr (routeKeyData X R)) Y (plusStrandName X R s) = plusStrandName X R s
  | [] => rfl
  | y :: Y => by
      show routeTr (routeKeyData X R) y (trW (routeTr (routeKeyData X R)) Y (plusStrandName X R s)) = _
      rw [trW_strand s Y, routeTr_strand]

/-- **The crossing of the forward colour of a side from the right with a word of names is the transport of the strand
through the word.** -/
theorem crossWordR_foldI (s : Bool) : ∀ (Y : Word), (∀ a ∈ Y, a.1 ∈ 𝐍) → ∀ e, crossWordR X R ex s false false Y = some e →
    HEq e (foldI (plusTIdxS X R ex) (plusTIdxS_words X R ex) 𝐟 𝐜 Y (plusStrandName X R s))
  | [], _, e, he => by
      simp only [crossWordR, Option.some.injEq] at he
      subst he
      exact (heq_castSource _ _).trans (heq_id_of_eq rfl)
  | y :: Y, hY, e, he => by
      have hy : y.1 ∈ 𝐍 := hY y List.mem_cons_self
      have hY' : ∀ a ∈ Y, a.1 ∈ 𝐍 := fun a ha => hY a (List.mem_cons_of_mem _ ha)
      obtain ⟨e₂, he₂⟩ := Option.isSome_iff_exists.mp (crossWordR_isSome X R ex s false false Y hY')
      have ih := crossWordR_foldI s Y hY' e₂ he₂
      have hmem := cross_mem_plusKeys (routeTable X R) (routeKeyData X R) ex s false true false hy
      rw [crossWordR, crossOneR, dif_pos hmem, Option.bind_some, he₂, Option.map_some, Option.some.injEq] at he
      subst he
      have hw := trW_strand X R s Y
      have hcol : colourAt X R s false = (plusStrandName X R s, false) := rfl
      refine (heq_castSource _ _).trans ((heq_castTarget _ _).trans ?_)
      refine heq_comp_of_heq ?_ ?_ ?_ ?_ ?_
      · (try simp only [plusLo, hcol, hw, trW, routeTr_strand]) <;> first | rfl | exact List.map_append .. | exact congrArg (fun l => _ ++ l) (List.map_append ..)
      · (try simp only [plusLo, hcol, hw, trW, routeTr_strand]) <;> first | rfl | exact List.map_append .. | exact congrArg (fun l => _ ++ l) (List.map_append ..)
      · (try simp only [plusLo, hcol, hw, trW, routeTr_strand]) <;> first | rfl | exact List.map_append .. | exact congrArg (fun l => _ ++ l) (List.map_append ..)
      · exact heq_tensor_of_heq rfl rfl (by (try simp only [plusLo, hcol, hw, trW, routeTr_strand]) <;> first | rfl | exact List.map_append .. | exact congrArg (fun l => _ ++ l) (List.map_append ..)) (by (try simp only [plusLo, hcol, hw, trW, routeTr_strand]) <;> first | rfl | exact List.map_append .. | exact congrArg (fun l => _ ++ l) (List.map_append ..)) HEq.rfl ih
      · refine (heq_castSource _ _).trans ?_
        refine heq_tensor_of_heq (by (try simp only [plusLo, hcol, hw, trW, routeTr_strand]) <;> first | rfl | exact List.map_append .. | exact congrArg (fun l => _ ++ l) (List.map_append ..)) (by (try simp only [plusLo, hcol, hw, trW, routeTr_strand]) <;> first | rfl | exact List.map_append .. | exact congrArg (fun l => _ ++ l) (List.map_append ..)) rfl rfl ?_ HEq.rfl
        · refine (heq_castSource _ _).trans ((heq_castTarget _ _).trans ?_)
          refine (heq_castTarget_castSource _ _ _).trans ?_
          exact (heq_transportLeaf_strand X R ex s y hy hmem _ hw).symm

/-- **The read crossing of the forward colour of a side from the right with a word of names is the transport read of
the strand through the word.** -/
theorem crossReadR_readI (s : Bool) (Y : Word) (hY : ∀ a ∈ Y, a.1 ∈ 𝐍) (e) (he : crossReadR X R ex s Y = some e) :
    HEq e (trReadI (plusTIdxS X R ex) (plusTIdxS_words X R ex) 𝐟 𝐜 Y (plusStrandName X R s)) := by
  unfold crossReadR at he
  obtain ⟨e₀, he₀, rfl⟩ := Option.map_eq_some_iff.mp he
  have hf := crossWordR_foldI X R ex s Y hY e₀ he₀
  have hw := trW_strand X R s Y
  have hcol : colourAt X R s false = (plusStrandName X R s, false) := rfl
  have hc : plusLo X R ex (colourAt X R s false) =
      (plusCore X R ex).lo (trW (routeTr (routeKeyData X R)) Y (plusStrandName X R s), false) := by
    rw [hw]
    rfl
  refine heq_comp_of_heq ?_ ?_ ?_ hf ?_
  · rw [List.map_append]
    rfl
  · show plusLo X R ex (colourAt X R s false) :: Y.map (plusLo X R ex) = _
    rw [hc]
    rfl
  · show plusLo X R ex (colourAt X R s false) :: Y.map (plusLo X R ex) = _
    rw [hc]
    rfl
  · exact heq_tensor_of_heq (congrArg (fun a => [a]) hc) (congrArg (fun a => [a]) hc) rfl rfl
      (heq_boundedRead_of_eq hc) HEq.rfl

/-! ## The transports of the route at the family of `D⁺` -/

section Congr

variable {n : ℕ} {S : CouponSignature n} (lo : Letter → Fin n) (cl : ℕ → Fin n) (tr : Letter → ℕ → ℕ)
  {tp tp' : Letter → ℕ → Fin S.coupons}
  {tin : ∀ x M, S.input (tp x M) = [lo x, cl M]} {tout : ∀ x M, S.output (tp x M) = [cl (tr x M), lo x]}
  {tin' : ∀ x M, S.input (tp' x M) = [lo x, cl M]} {tout' : ∀ x M, S.output (tp' x M) = [cl (tr x M), lo x]}

/-- **A transport is determined by its letter transports at its running currents.** -/
theorem transportFold_congr_at (P : ℕ → Prop) (hP : ∀ x M, P M → P (tr x M))
    (htp : ∀ x M, P M → tp x M = tp' x M) : ∀ (Y : Word) (M : ℕ), P M →
    transportFold lo cl tr tp tin tout Y M = transportFold lo cl tr tp' tin' tout' Y M
  | [], _, _ => rfl
  | x :: Y, M, hM => by
      have hY : P (trW tr Y M) := by
        clear x
        induction Y with
        | nil => exact hM
        | cons z Z ih => exact hP z _ ih
      have ih := transportFold_congr_at P hP htp Y M hM
      have hc : HEq (SymPlGH.Evaluation.Odd.Record.Expr.coupon (S := S) (tp x (trW tr Y M)))
          (SymPlGH.Evaluation.Odd.Record.Expr.coupon (S := S) (tp' x (trW tr Y M))) := by
        rw [htp x _ hY]
      have hl : transportLeaf lo cl tr tp tin tout x (trW tr Y M) =
          transportLeaf lo cl tr tp' tin' tout' x (trW tr Y M) :=
        eq_of_heq (((heq_transportLeaf_coupon lo cl tr tp tin tout x _).trans hc).trans
          (heq_transportLeaf_coupon lo cl tr tp' tin' tout' x _).symm)
      show SymPlGH.Evaluation.Odd.Record.Expr.comp _ _ = SymPlGH.Evaluation.Odd.Record.Expr.comp _ _
      rw [ih, hl]

/-- **A transport read is determined by its letter transports at its running currents.** -/
theorem transportRead_congr_at (P : ℕ → Prop) (hP : ∀ x M, P M → P (tr x M))
    (htp : ∀ x M, P M → tp x M = tp' x M) (Y : Word) (M : ℕ) (hM : P M) :
    transportRead lo cl tr tp tin tout Y M = transportRead lo cl tr tp' tin' tout' Y M := by
  unfold transportRead
  rw [transportFold_congr_at lo cl tr P hP htp Y M hM]

end Congr

/-- **The transport read of the route at a bank current is that of the family of `D⁺`.** -/
theorem trReadI_plusTIdxS (Y : Word) (N : ℕ) (hN : RouteCurTD X N) :
    trReadI (plusTIdx X R ex) (plusTIdx_words X R ex) 𝐟 𝐜 Y N =
      trReadI (plusTIdxS X R ex) (plusTIdxS_words X R ex) 𝐟 𝐜 Y N :=
  transportRead_congr_at _ _ _ (RouteCurTD X) (fun x M hM => routeCur_tr X R x M hM)
    (fun x M hM => by rw [tpI, tpI, plusTIdxS_cur X R ex x M hM]) Y N hN

/-! ## Every entry of the table is a transport read of the family -/

/-- **Every entry of the table of `D⁺` is the transport read of a current of `D⁺` through a word of old letters**:
a read crossing at the strand of its side, a transport entry at its bank current. -/
theorem plusTableT_trReadS {l : ℕ} {u v : Word}
    {e : OExpr (plusRD X R ex).signature (u.map (plusLo X R ex)) (v.map (plusLo X R ex))}
    (he : plusTableT X R ex l u v = some e) :
    l = plusTrLabel X R ∧ ∃ (Y : Word) (N : ℕ), u = Y ++ [(N, false)] ∧
      v = (trW (routeTr (routeKeyData X R)) Y N, false) :: Y ∧ (∀ y ∈ Y, y.1 ∈ (routeTable X R).oldLetters) ∧
      plusCurS X R N ∧ HEq e (trReadI (plusTIdxS X R ex) (plusTIdxS_words X R ex) 𝐟 𝐜 Y N) := by
  obtain ⟨hl, hc | ⟨-, ht⟩⟩ := plusTableT_cases X R ex he
  · obtain ⟨s, Y, rfl, rfl, hY, e', he', hee⟩ := crossTable_shape X R ex hc
    refine ⟨hl, Y, plusStrandName X R s, rfl, ?_, hY, plusCurS_strand X R s,
      hee.trans (crossReadR_readI X R ex s Y (fun a ha => routeNames_old X R _ (hY a ha)) e' he')⟩
    rw [trW_strand]
    rfl
  · obtain ⟨Y, N, hu, hv, hY, hN, hee⟩ := transTable_trGuard X R ex ht
    exact ⟨hl, Y, N, hu, hv, hY, Or.inl hN, hee.trans (heq_of_eq (trReadI_plusTIdxS X R ex Y N hN))⟩

theorem plusTableT_trReadAt (u v : Word)
    (e : OExpr (plusRD X R ex).signature (u.map (plusLo X R ex)) (v.map (plusLo X R ex)))
    (he : plusTableT X R ex (plusTrLabel X R) u v = some e) :
    ∃ (Y : Word) (N : ℕ), u = Y ++ [(N, false)] ∧ v = (trW (routeTr (routeKeyData X R)) Y N, false) :: Y ∧
      HEq e (trReadI (plusTIdxS X R ex) (plusTIdxS_words X R ex) 𝐟 𝐜 Y N) := by
  obtain ⟨-, Y, N, hu, hv, -, -, hq⟩ := plusTableT_trReadS X R ex he
  exact ⟨Y, N, hu, hv, hq⟩

theorem plusTableT_curS (u v : Word)
    (e : OExpr (plusRD X R ex).signature (u.map (plusLo X R ex)) (v.map (plusLo X R ex)))
    (he : plusTableT X R ex (plusTrLabel X R) u v = some e) (Y : Word) (N : ℕ) (hu : u = Y ++ [(N, false)]) :
    plusCurS X R N := by
  obtain ⟨-, Y', N', hu', -, -, hN, -⟩ := plusTableT_trReadS X R ex he
  rw [(eq_of_append_single_eq (hu.symm.trans hu')).2]
  exact hN

theorem plusTableT_oldS (u v : Word)
    (e : OExpr (plusRD X R ex).signature (u.map (plusLo X R ex)) (v.map (plusLo X R ex)))
    (he : plusTableT X R ex (plusTrLabel X R) u v = some e) (Y : Word) (N : ℕ) (hu : u = Y ++ [(N, false)]) :
    ∀ y ∈ Y, y.1 ∈ (routeTable X R).oldLetters := by
  obtain ⟨-, Y', N', hu', -, hY, -, -⟩ := plusTableT_trReadS X R ex he
  rw [(eq_of_append_single_eq (hu.symm.trans hu')).1]
  exact hY

/-- **The typed image of every entry of the table of `D⁺` is a transport node at the typed datum**, at the transports of the states of the currents of `D⁺` (the bank letters and the
strands): at a key whose port word is the typed source port word of the entry at its left lift, the port word is a
typed travelling word of old letters followed by a current, the transport read of the states on it is the typed image
of the entry, and its cap against its dual word is the genuine cap of its dual word. The field `htrans` of the facts
of the walk. -/
theorem plusTransportNodeTS
    (I : (routeLifted (plusTD X R ex) 𝐟 𝐜 𝐬).CouponImage (routeMat (plusCore X R ex) 𝐟 𝐜))
    (hI : I.coupon = routeTypedCoupon (plusTypedCouponsOf X R ex)) (ws : WordProgram) (P' : DecoProgram)
    (a b : ℕ × Bool)
    (e : OExpr (plusRD X R ex).signature ((portWordAt ws a).map (plusLo X R ex)) ((portWordAt ws b).map (plusLo X R ex)))
    (he : plusTableT X R ex (plusTrLabel X R) (portWordAt ws a) (portWordAt ws b) = some e)
    (ρ : Equiv.Perm (ClassVariant D DL DR C)) (hU : Expr.Untwisted (routeLifted (plusTD X R ex) 𝐟 𝐜 𝐬).σ e)
    (i : ℕ) (fb : Bool)
    (hpw : pw (eraseDecorated P') i (!fb) = typedWordAt (routeLifted (plusTD X R ex) 𝐟 𝐜 𝐬) (plusLo X R ex)
      (routeTypedLetter 𝐍 𝐬) (portWordAt ws a)
        (leftLift (routeLifted (plusTD X R ex) 𝐟 𝐜 𝐬).σ ((portWordAt ws a).map (plusLo X R ex)) ρ)) :
    TransportNodeT (plusTD X R ex).lo ((plusTD X R ex).lo_dual_datum (f := 𝐟) (conj := 𝐜)) P'
      (stateLoT (plusTD X R ex) 𝐬) (stateCl (plusTD X R ex) 𝐬 (plusCurS X R) (routeM₀ X))
      (stateTrT (routeKeyData X R) 𝐬 (plusCurS X R) (routeM₀ X)) (plusStateTpS X R ex)
      (plusStateTpS_input X R ex) (plusStateTpS_output X R ex)
      (stateCapG (plusTD X R ex) 𝐬 𝐟 𝐜 (cur := plusCurS X R) (m₀ := routeM₀ X)
        (tablePerm_dual D DL DR C X.fixed X.finite))
      (fun y => ∃ x : Letter, x.1 ∈ (routeTable X R).oldLetters ∧ untypeL y = canonLetter 𝐍 x) i (!fb)
      ⟨_, _, LiftedLetters.typedImage I ρ e hU⟩ :=
  transportNodeTI (plusTD X R ex) (plusTIdxS X R ex) (plusTIdxS_words X R ex) (plusTIdxS_canon X R ex) 𝐬
    (plusTypedCouponsOf X R ex) 𝐟 𝐜 (plusCurS_perm X R) (plusCurS_tr X R) (plusCurS_m₀ X R) (plusCurS_canon X R) I hI
    (plusTableT_trReadAt X R ex) (plusTableT_curS X R ex) (tablePerm_dual D DL DR C X.fixed X.finite)
    (plusTableT_oldS X R ex) ws P' a b e he ρ hU i fb hpw

end SymPlGH.Paper.Section14Record
