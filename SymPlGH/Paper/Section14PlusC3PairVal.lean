module

public import SymPlGH.Paper.Section14PlusColourRule3Key
public import SymPlGH.Paper.Section14PlusDiscFrontVarsReads
public import SymPlGH.Paper.Section14PlusKeyInnerVals
public import SymPlGH.Paper.Section14PlusWrapKeyVal

/-!
# The value of a pairing key is a multiple of that of the paired disc (proof of Lemma 14.36, Rule 3 of the fold)

At a key of the list of the fold whose disc is the pairing of a closing, `Y` of old letters, the disc it pairs stands at
the position followed by `compL` at the same station. With the colour summands summed (`plusKeyDiscSum`), the value of
the key is the constant of the cap times the value of the key of the paired disc (Lemma 14.52), when the fronts of the
two keys are read at their coordinates and the coordinates of the paired disc are those of the pairing with the
coordinates of the readers of the cap inserted (`plusKeyDiscSum_close_pair`); the constant does not vanish when the legs
of the cap agree.

* `heq_triple_mk`, `dropLab_heq_self_of_readSlots`: labels read down with no reader replaced;
* `plus_close_pair_rows`: **Rule 3 at the pairing of a closing with the readers at `Q` replaced**, the numbers of the
  paired disc those of the pairing with the numbers read by the cap inserted;
* `plusKeyDiscSum_close_pair`: **the value of the key of a pairing of a closing is a multiple of the value of the key of
  the paired disc**.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

/-! ## Labels read down with no reader replaced -/

section Generic

open SymPlGH.Evaluation.Odd.Record

variable {n : ℕ} {S : CouponSignature n} {G : Type} {readers : Fin n → ℕ}

/-- **No label is changed when `Q` is false at every reader slot of the expression.** -/
theorem dropLab_heq_self_of_readSlots : ∀ (Q : ℕ → Bool) {u v : List (Fin n)} (e : Expr S u v)
    (ℓ : Expr.Labels G readers e), (∀ p ∈ readSlots e, Q p = false) → HEq (dropLab Q e ℓ) ℓ
  | _, _, _, .coupon _, _, _ => HEq.rfl
  | _, _, _, .id _, _, _ => HEq.rfl
  | Q, _, _, .read a, ℓ, h => by
      change HEq (readOrIdLab (Q 1) a ℓ) ℓ
      have h1 : Q 1 = false := h 1 (List.mem_singleton_self _)
      revert ℓ
      rw [h1]
      intro ℓ
      exact HEq.rfl
  | Q, _, _, .comp f g, ℓ, h =>
      heq_triple_mk ℓ.1
        (dropLab_heq_self_of_readSlots _ f ℓ.2.1 (fun p hp => h _ (List.mem_append_left _ (List.mem_map_of_mem hp))))
        (dropLab_heq_self_of_readSlots _ g ℓ.2.2 (fun p hp => h _ (List.mem_append_right _ (List.mem_map_of_mem hp))))
  | Q, _, _, .tensor f g, ℓ, h =>
      heq_triple_mk ℓ.1
        (dropLab_heq_self_of_readSlots _ f ℓ.2.1 (fun p hp => h _ (List.mem_append_left _ (List.mem_map_of_mem hp))))
        (dropLab_heq_self_of_readSlots _ g ℓ.2.2 (fun p hp => h _ (List.mem_append_right _ (List.mem_map_of_mem hp))))

theorem tsel_letters_append₃ {readers' : Fin n → ℕ} (A B C : TSel readers') :
    TSel.letters (A ++ (B ++ C)) = TSel.letters A ++ (TSel.letters B ++ TSel.letters C) := by
  simp [TSel.letters]

theorem pathWO_nil_at {u v : List (Fin n)} (e : Expr S u v) : (pathWO e []).2 = 0 := by
  cases e <;> rfl

end Generic

open SymPlGH.Paper.StepsDiscs SymPlGH.Paper.Section14Composite
open Matrix SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner
  SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Typed SymPlGH.Paper.StepsDirections SymPlGH.Paper.MovingNames
open SymPlGH.Problem.CaiChen SymPlGH.Evaluation.Summation SymPlGH.Complexity.Structured
open SymPlGH.Paper.Decorations SymPlGH.Paper.Section14RecordKit

attribute [local instance] Classical.propDecidable

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  {period' : ℕ} {Cp : FramedCyclicPresentation D period'}

set_option quotPrecheck false
set_option hygiene false

/-- The section of the field of the letters. -/
local notation "𝐟" => rangeSection (routeLetters X).K
/-- The conjugation of the field of the letters. -/
local notation "𝐜" => starRingEnd (routeLetters X).K.K
/-- The lifted letters of the expansion of the run on the letters of its untyped datum. -/
local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X (routeTyping X) (concExtra X)) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X (routeTyping X) (concExtra X))
/-- The readers of the letters of the untyped datum. -/
local notation "𝐫𝐝" => fun a => (plusRD X (routeTyping X) (concExtra X)).readerCount a
/-- The readers of the typed letters at the lifts. -/
local notation "𝐡𝐫" => fun l a => plusTD_readerCount_lifted X (routeTyping X) (concExtra X)
  (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K) (routePerm X) l a
local notation "𝐦𝐌" => routeMatM (plusCore X (routeTyping X) (concExtra X)) 𝐟 𝐜
local notation "𝐥𝐰" => plusTD_laws X (routeTyping X) (concExtra X)
local notation "𝐀" => plusTwist X (routeTyping X) (concExtra X)
local notation "𝐚𝐜𝐭" => plusAct X (routeTyping X) (concExtra X)
local notation "𝐌" => plusML X (routeTyping X) (concExtra X)
local notation "𝐌𝐋" => plusMLs X (routeTyping X) (concExtra X)
local notation "𝐕" => ClassVariant D DL DR C
local notation "𝐔" => plusRD X (routeTyping X) (concExtra X)
local notation "𝐓𝐃" => plusTDatum X (routeTyping X) (concExtra X)
local notation "𝐏" => (plusTDatum X (routeTyping X) (concExtra X)).Perms
/-- The slot width of the expansion of the run. -/
local notation "𝐝" => (plusTDatum X (routeTyping X) (concExtra X)).slotWidth


/-- The letter map of the expansion. -/
local notation "𝐥𝐨" => plusLo X (routeTyping X) (concExtra X)
/-- The datum letters of the duals of the letters. -/
local notation "𝐡𝐝" => (plusCore X (routeTyping X) (concExtra X)).lo_dual_datum (f := rangeSection (routeLetters X).K)
  (conj := starRingEnd (routeLetters X).K.K)
/-- The kinds of the terms over the program of a record. -/
local notation "𝐊" r₀ => plusKinds (concreteCat X) (Record.program r₀)
/-- The coordinates of the colour turns of the closed expression of a record. -/
local notation "𝐜𝐪" r₀ => plusColourCoords X (routeTyping X) (concExtra X) (concreteCat X) (Record.program r₀)
  (runWs X Cp r₀) (runText X Cp r₀)


omit [Nonempty (Fin q)] in
/-- A numbered word is determined by its letters and its numbers. -/
theorem tsel_eq_of_vals {n : ℕ} {readers : Fin n → ℕ} : ∀ (tw tw' : TSel readers), tw.letters = tw'.letters →
    tw.map (fun s => s.2.val) = tw'.map (fun s => s.2.val) → tw = tw'
  | [], [], _, _ => rfl
  | [], _ :: _, hl, _ => by simp [TSel.letters] at hl
  | _ :: _, [], hl, _ => by simp [TSel.letters] at hl
  | ⟨a, x⟩ :: tw, ⟨b, y⟩ :: tw', hl, hv => by
      simp only [TSel.letters, List.map_cons, List.cons.injEq] at hl hv
      obtain ⟨rfl, hl⟩ := hl
      obtain ⟨hxy, hv⟩ := hv
      have : x = y := Fin.ext hxy
      subst this
      rw [tsel_eq_of_vals tw tw' hl hv]

omit [Nonempty (Fin q)] in
/-- A numbered word is determined by its letters and the numbers it reads at coordinates. -/
theorem tsel_eq_of_readAt {n : ℕ} {readers : Fin n → ℕ} {vals : ℕ → ℕ} {tw tw' : TSel readers} {fv : List ℕ}
    (hl : tw.letters = tw'.letters) (h : TSelReadAt vals tw fv) (h' : TSelReadAt vals tw' fv) : tw = tw' :=
  tsel_eq_of_vals tw tw' hl (h.trans h'.symm)

/-- The tail of the pairing of a closing: the read cap of `w` between identities. -/
abbrev plusCloseTail (Lw Rw w : Word) : Expr (𝐔).signature (Lw.map 𝐥𝐨 ++ ((WordNode.dualWord w ++ w).map 𝐥𝐨 ++ Rw.map 𝐥𝐨))
    (Lw.map 𝐥𝐨 ++ ([] ++ Rw.map 𝐥𝐨)) :=
  Expr.tensor (leafIdent (𝐔).signature (Lw.map 𝐥𝐨))
    (Expr.tensor (readCap 𝐥𝐨 (letterCapOf 𝐥𝐨 (𝐡𝐝)) w) (leafIdent (𝐔).signature (Rw.map 𝐥𝐨)))

/-- The station rows along an equality of expressions with the same words, at the transported labels. -/
theorem plus_stationRow_eq_expr {u v : List (Fin (𝐔).letters)} {e e' : Expr (𝐔).signature u v} (h : e = e')
    (l₀ : Expr.Labels 𝐏 (𝐫𝐝) e) :
    ∃ l' : Expr.Labels 𝐏 (𝐫𝐝) e', HEq l₀ l' ∧
      ∀ (ρ : Equiv.Perm 𝐕) (tw : TSel (𝐫𝐝)) (hw : tw.letters = v) (c : Fin (𝐌).blocks),
        stationRow (𝐌𝐋) (𝐓𝐋𝐔) (𝐦𝐌) (𝐀) (𝐫𝐝) (𝐡𝐫) ρ ((𝐔).toMirrors e) ((𝐔).labelsToMirrors e l₀) tw hw c =
          stationRow (𝐌𝐋) (𝐓𝐋𝐔) (𝐦𝐌) (𝐀) (𝐫𝐝) (𝐡𝐫) ρ ((𝐔).toMirrors e') ((𝐔).labelsToMirrors e' l') tw hw c := by
  subst h
  exact ⟨l₀, HEq.rfl, fun _ _ _ _ => rfl⟩

/-- The consistency along an equality of expressions with the same words, at the transported labels. -/
theorem plus_consistent_eq_expr {u v : List (Fin (𝐔).letters)} {e e' : Expr (𝐔).signature u v} (h : e = e')
    (l₀ : Expr.Labels 𝐏 (𝐫𝐝) e) (l' : Expr.Labels 𝐏 (𝐫𝐝) e') (hl : HEq l₀ l') (ρ : Equiv.Perm 𝐕)
    (hc : (𝐓𝐃).LiftConsistentNode (𝐥𝐰) (𝐓𝐋𝐔).dim (𝐓𝐋𝐔).σ ((𝐓𝐋𝐔).passage (𝐥𝐰)) (𝐦𝐌) (𝐀) (𝐚𝐜𝐭) (𝐫𝐝) ρ
      ((𝐔).toMirrors e) ((𝐔).labelsToMirrors e l₀)) :
    (𝐓𝐃).LiftConsistentNode (𝐥𝐰) (𝐓𝐋𝐔).dim (𝐓𝐋𝐔).σ ((𝐓𝐋𝐔).passage (𝐥𝐰)) (𝐦𝐌) (𝐀) (𝐚𝐜𝐭) (𝐫𝐝) ρ
      ((𝐔).toMirrors e') ((𝐔).labelsToMirrors e' l') := by
  subst h
  cases hl
  exact hc

theorem prod_snd_fst_of_heq {G B C C' : Type} (x : G × B × C) (y : G × B × C') (h : HEq x y) (hC : C = C') :
    x.2.1 = y.2.1 := by
  subst hC
  cases h
  rfl

theorem prod_snd_snd_of_heq {G B C C' : Type} (x : G × B × C) (y : G × B × C') (h : HEq x y) (hC : C = C') :
    HEq x.2.2 y.2.2 := by
  subst hC
  cases h
  rfl

/-- The station rows at equal labels and equal numbers. -/
theorem plus_stationRow_congr₂ {u v : List (Fin (𝐔).letters)} (e : Expr (𝐔).withMirrors.signature u v)
    {μ μ' : Expr.Labels 𝐏 (𝐫𝐝) e} (hμ : μ = μ') {tw tw' : TSel (𝐫𝐝)} (htw : tw = tw') (hw : tw.letters = v)
    (hw' : tw'.letters = v) (ρ : Equiv.Perm 𝐕) (c : Fin (𝐌).blocks) :
    stationRow (𝐌𝐋) (𝐓𝐋𝐔) (𝐦𝐌) (𝐀) (𝐫𝐝) (𝐡𝐫) ρ e μ tw hw c = stationRow (𝐌𝐋) (𝐓𝐋𝐔) (𝐦𝐌) (𝐀) (𝐫𝐝) (𝐡𝐫) ρ e μ' tw' hw' c := by
  subst hμ htw
  rfl

set_option maxHeartbeats 8000000 in
/-- **Rule 3 at the pairing of a closing with the readers at `Q` replaced** (Lemma 14.52): when `Q` misses the readers
of the cap, the station row of the pairing at the numbers `tw` of its front is the constant of the cap times the
station row of the paired disc, with its readers at the shifted coordinates replaced, at the numbers `tw'` of its front,
those of `tw` with the numbers read by the cap inserted; the constant does not vanish when the legs of the cap agree. -/
theorem plus_close_pair_rows (Lw Rw w : Word) {u : List (Fin (𝐔).letters)}
    (eD : Expr (𝐔).signature u (Lw.map 𝐥𝐨 ++ ((WordNode.dualWord w ++ w).map 𝐥𝐨 ++ Rw.map 𝐥𝐨))) (Q : ℕ → Bool)
    (hfree : ∀ i ∈ readSlots (plusCloseTail X Lw Rw w), Q (i + (1 + Expr.arity eD)) = false)
    (lab : Expr.Labels 𝐏 (𝐫𝐝) (closeTermE (𝐔) 𝐥𝐨 (𝐡𝐝) (Lw.map 𝐥𝐨) (Rw.map 𝐥𝐨) w eD))
    (ρ : Equiv.Perm 𝐕) (c : Fin (𝐌).blocks) (tw : TSel (𝐫𝐝)) (hw : tw.letters = Lw.map 𝐥𝐨 ++ ([] ++ Rw.map 𝐥𝐨))
    (tw' : TSel (𝐫𝐝)) (hw' : tw'.letters = Lw.map 𝐥𝐨 ++ ((WordNode.dualWord w ++ w).map 𝐥𝐨 ++ Rw.map 𝐥𝐨))
    (htw' : tw' = (tselTake tw hw).1 ++ (tselOfReads _ lab.2.2.2.2.2.1.2.1 ++ (tselDrop tw hw).1))
    (hcons : (𝐓𝐃).LiftConsistentNode (𝐥𝐰) (𝐓𝐋𝐔).dim (𝐓𝐋𝐔).σ ((𝐓𝐋𝐔).passage (𝐥𝐰)) (𝐦𝐌) (𝐀) (𝐚𝐜𝐭) (𝐫𝐝) ρ
      ((𝐔).toMirrors (dropReads Q (closeTermE (𝐔) 𝐥𝐨 (𝐡𝐝) (Lw.map 𝐥𝐨) (Rw.map 𝐥𝐨) w eD)))
      ((𝐔).labelsToMirrors _ (dropLab Q _ lab)))
    (hl : ∀ a ∈ Lw.map 𝐥𝐨 ++ ((WordNode.dualWord w ++ w).map 𝐥𝐨 ++ Rw.map 𝐥𝐨), ∀ l, (𝐌).isLine ((𝐓𝐋𝐔).lo l a)) :
    stationRow (𝐌𝐋) (𝐓𝐋𝐔) (𝐦𝐌) (𝐀) (𝐫𝐝) (𝐡𝐫) ρ
        ((𝐔).toMirrors (dropReads Q (closeTermE (𝐔) 𝐥𝐨 (𝐡𝐝) (Lw.map 𝐥𝐨) (Rw.map 𝐥𝐨) w eD)))
        ((𝐔).labelsToMirrors _ (dropLab Q _ lab)) tw hw c =
      capConst (𝐌𝐋) (plusLoopCaps X (routeTyping X) (concExtra X)) (𝐡𝐫) (leftLift (𝐓𝐋𝐔).σ (Rw.map 𝐥𝐨) ρ)
          (w.map 𝐥𝐨).reverse
          ((𝐓𝐋𝐔).selWord (𝐫𝐝) (𝐡𝐫) (tselOfReads _ lab.2.2.2.2.2.1.2.1)
            (leftLift (𝐓𝐋𝐔).σ ((WordNode.dualWord w ++ w).map 𝐥𝐨) (leftLift (𝐓𝐋𝐔).σ (Rw.map 𝐥𝐨) ρ)))
          (((𝐌).leftOf ((𝐓𝐋𝐔).selWord (𝐫𝐝) (𝐡𝐫) (tselDrop tw hw).1 (leftLift (𝐓𝐋𝐔).σ (Rw.map 𝐥𝐨) ρ)) c).getD c) •
        stationRow (𝐌𝐋) (𝐓𝐋𝐔) (𝐦𝐌) (𝐀) (𝐫𝐝) (𝐡𝐫) ρ ((𝐔).toMirrors (dropReads (fun i => Q (i + 1)) eD))
          ((𝐔).labelsToMirrors _ (dropLab (fun i => Q (i + 1)) eD lab.2.1)) tw' hw' c ∧
    (LegsAgree (plusLoopCaps X (routeTyping X) (concExtra X)) (leftLift (𝐓𝐋𝐔).σ (Rw.map 𝐥𝐨) ρ) (w.map 𝐥𝐨).reverse
        ((𝐓𝐋𝐔).selWord (𝐫𝐝) (𝐡𝐫) (tselOfReads _ lab.2.2.2.2.2.1.2.1)
          (leftLift (𝐓𝐋𝐔).σ ((WordNode.dualWord w ++ w).map 𝐥𝐨) (leftLift (𝐓𝐋𝐔).σ (Rw.map 𝐥𝐨) ρ)))
        (((𝐌).leftOf ((𝐓𝐋𝐔).selWord (𝐫𝐝) (𝐡𝐫) (tselDrop tw hw).1 (leftLift (𝐓𝐋𝐔).σ (Rw.map 𝐥𝐨) ρ)) c).getD c) →
      capConst (𝐌𝐋) (plusLoopCaps X (routeTyping X) (concExtra X)) (𝐡𝐫) (leftLift (𝐓𝐋𝐔).σ (Rw.map 𝐥𝐨) ρ)
          (w.map 𝐥𝐨).reverse
          ((𝐓𝐋𝐔).selWord (𝐫𝐝) (𝐡𝐫) (tselOfReads _ lab.2.2.2.2.2.1.2.1)
            (leftLift (𝐓𝐋𝐔).σ ((WordNode.dualWord w ++ w).map 𝐥𝐨) (leftLift (𝐓𝐋𝐔).σ (Rw.map 𝐥𝐨) ρ)))
          (((𝐌).leftOf ((𝐓𝐋𝐔).selWord (𝐫𝐝) (𝐡𝐫) (tselDrop tw hw).1 (leftLift (𝐓𝐋𝐔).σ (Rw.map 𝐥𝐨) ρ)) c).getD c) ≠ 0) := by
  have eT := closeTermE_dropReads (𝐔) 𝐥𝐨 (𝐡𝐝) (Lw.map 𝐥𝐨) (Rw.map 𝐥𝐨) w eD Q hfree
  obtain ⟨μ, hμ, hrow⟩ := plus_stationRow_eq_expr X eT (dropLab Q _ lab)
  have hc' := plus_consistent_eq_expr X eT _ μ hμ ρ hcons
  have hT : dropReads (fun i => Q (i + (1 + Expr.arity eD))) (plusCloseTail X Lw Rw w) = (plusCloseTail X Lw Rw w) :=
    dropReads_eq_self_of_readSlots _ _ hfree
  have h21 : μ.2.1 = dropLab (fun i => Q (i + 1)) eD lab.2.1 :=
    (prod_snd_fst_of_heq (dropLab Q _ lab) μ hμ (congrArg (Expr.Labels 𝐏 (𝐫𝐝)) hT)).symm
  have h22 : μ.2.2 = lab.2.2 := by
    have a := prod_snd_snd_of_heq (dropLab Q _ lab) μ hμ (congrArg (Expr.Labels 𝐏 (𝐫𝐝)) hT)
    exact eq_of_heq (a.symm.trans (dropLab_heq_self_of_readSlots _ _ lab.2.2 hfree))
  obtain ⟨e1, -, e3⟩ := plusClose_rule3_any X (routeTyping X) (concExtra X) Lw Rw w
    (dropReads (fun i => Q (i + 1)) eD) ρ c μ (tselTake tw hw).1 (tselDrop tw hw).1 (tselTake tw hw).2
    (tselDrop tw hw).2 hc' hl
  have hcap : μ.2.2.2.2.2.1.2.1 = lab.2.2.2.2.2.1.2.1 := by rw [h22]
  rw [hcap] at e3
  refine ⟨?_, e3⟩
  refine (hrow ρ tw hw c).trans ((stationRow_front_congr X _ _ (tselTake_append tw hw).symm hw _ c).trans (e1.trans ?_))
  congr 1
  · rw [hcap]
  · exact plus_stationRow_congr₂ X _ (by rw [h21]; rfl) (by rw [htw', hcap]) _ _ ρ c

set_option maxHeartbeats 8000000 in
/-- **Rule 3 at the pairing of a rotation with the readers at `Q` replaced** (Lemma 14.52): when `Q` misses the
readers of the expanded pairing, the station row of the pairing at the numbers `tw` of its front is the constant of the cap times the
station row of the paired disc, with its readers at the shifted coordinates replaced, at the numbers `tw'` of its front,
those of `tw` with the numbers read by the cap inserted; the constant does not vanish when the legs of the cap agree. -/
theorem plus_rotate_pair_rows (Lw Rw Yr : Word) {u : List (Fin (𝐔).letters)}
    (eD : Expr (𝐔).signature u (Lw.map 𝐥𝐨 ++ (rotWord (𝐔) 𝐥𝐨 Yr ++ Rw.map 𝐥𝐨))) (Q : ℕ → Bool)
    (hfree : ∀ i ∈ readSlots (Expr.tensor (leafIdent (𝐔).signature (Lw.map 𝐥𝐨))
      (Expr.tensor (rotCapE (𝐔) 𝐥𝐨 (𝐡𝐝) Yr) (leafIdent (𝐔).signature (Rw.map 𝐥𝐨)))), Q (i + (1 + Expr.arity eD)) = false)
    (lab : Expr.Labels 𝐏 (𝐫𝐝) (rotTermE (𝐔) 𝐥𝐨 (𝐡𝐝) (Lw.map 𝐥𝐨) (Rw.map 𝐥𝐨) Yr eD))
    (ρ : Equiv.Perm 𝐕) (c : Fin (𝐌).blocks) (tw : TSel (𝐫𝐝)) (hw : tw.letters = Lw.map 𝐥𝐨 ++ ([] ++ Rw.map 𝐥𝐨))
    (tw' : TSel (𝐫𝐝)) (hw' : tw'.letters = Lw.map 𝐥𝐨 ++ (rotWord (𝐔) 𝐥𝐨 Yr ++ Rw.map 𝐥𝐨))
(vals : ℕ → ℕ) (fv : List ℕ) (hr' : TSelReadAt vals tw' fv)
    (hr : TSelReadAt vals ((tselTake tw hw).1 ++ (rotTselM (R := 𝐓𝐃) (readers := 𝐫𝐝) (𝐔) 𝐥𝐨 (𝐡𝐝) Yr
      ((𝐔).labelsToMirrors _ lab.2.2.2.2.2.1) ++ (tselDrop tw hw).1)) fv)
    (hcons : (𝐓𝐃).LiftConsistentNode (𝐥𝐰) (𝐓𝐋𝐔).dim (𝐓𝐋𝐔).σ ((𝐓𝐋𝐔).passage (𝐥𝐰)) (𝐦𝐌) (𝐀) (𝐚𝐜𝐭) (𝐫𝐝) ρ
      ((𝐔).toMirrors (dropReads Q (rotTermE (𝐔) 𝐥𝐨 (𝐡𝐝) (Lw.map 𝐥𝐨) (Rw.map 𝐥𝐨) Yr eD)))
      ((𝐔).labelsToMirrors _ (dropLab Q _ lab)))
    (hl : ∀ a ∈ Lw.map 𝐥𝐨 ++ (rotWord (𝐔) 𝐥𝐨 Yr ++ Rw.map 𝐥𝐨), ∀ l, (𝐌).isLine ((𝐓𝐋𝐔).lo l a)) :
    stationRow (𝐌𝐋) (𝐓𝐋𝐔) (𝐦𝐌) (𝐀) (𝐫𝐝) (𝐡𝐫) ρ
        ((𝐔).toMirrors (dropReads Q (rotTermE (𝐔) 𝐥𝐨 (𝐡𝐝) (Lw.map 𝐥𝐨) (Rw.map 𝐥𝐨) Yr eD)))
        ((𝐔).labelsToMirrors _ (dropLab Q _ lab)) tw hw c =
      capConst (𝐌𝐋) (plusLoopCaps X (routeTyping X) (concExtra X)) (𝐡𝐫) (leftLift (𝐓𝐋𝐔).σ (Rw.map 𝐥𝐨) ρ)
          (Yr.map 𝐥𝐨).reverse
          ((𝐓𝐋𝐔).selWord (𝐫𝐝) (𝐡𝐫) (rotTselM (R := 𝐓𝐃) (readers := 𝐫𝐝) (𝐔) 𝐥𝐨 (𝐡𝐝) Yr ((𝐔).labelsToMirrors _ lab.2.2.2.2.2.1))
            (leftLift (𝐓𝐋𝐔).σ (rotWord (𝐔) 𝐥𝐨 Yr) (leftLift (𝐓𝐋𝐔).σ (Rw.map 𝐥𝐨) ρ)))
          (((𝐌).leftOf ((𝐓𝐋𝐔).selWord (𝐫𝐝) (𝐡𝐫) (tselDrop tw hw).1 (leftLift (𝐓𝐋𝐔).σ (Rw.map 𝐥𝐨) ρ)) c).getD c) •
        stationRow (𝐌𝐋) (𝐓𝐋𝐔) (𝐦𝐌) (𝐀) (𝐫𝐝) (𝐡𝐫) ρ ((𝐔).toMirrors (dropReads (fun i => Q (i + 1)) eD))
          ((𝐔).labelsToMirrors _ (dropLab (fun i => Q (i + 1)) eD lab.2.1)) tw' hw' c ∧
    (LegsAgree (plusLoopCaps X (routeTyping X) (concExtra X)) (leftLift (𝐓𝐋𝐔).σ (Rw.map 𝐥𝐨) ρ) (Yr.map 𝐥𝐨).reverse
        ((𝐓𝐋𝐔).selWord (𝐫𝐝) (𝐡𝐫) (rotTselM (R := 𝐓𝐃) (readers := 𝐫𝐝) (𝐔) 𝐥𝐨 (𝐡𝐝) Yr ((𝐔).labelsToMirrors _ lab.2.2.2.2.2.1))
          (leftLift (𝐓𝐋𝐔).σ (rotWord (𝐔) 𝐥𝐨 Yr) (leftLift (𝐓𝐋𝐔).σ (Rw.map 𝐥𝐨) ρ)))
        (((𝐌).leftOf ((𝐓𝐋𝐔).selWord (𝐫𝐝) (𝐡𝐫) (tselDrop tw hw).1 (leftLift (𝐓𝐋𝐔).σ (Rw.map 𝐥𝐨) ρ)) c).getD c) →
      capConst (𝐌𝐋) (plusLoopCaps X (routeTyping X) (concExtra X)) (𝐡𝐫) (leftLift (𝐓𝐋𝐔).σ (Rw.map 𝐥𝐨) ρ)
          (Yr.map 𝐥𝐨).reverse
          ((𝐓𝐋𝐔).selWord (𝐫𝐝) (𝐡𝐫) (rotTselM (R := 𝐓𝐃) (readers := 𝐫𝐝) (𝐔) 𝐥𝐨 (𝐡𝐝) Yr ((𝐔).labelsToMirrors _ lab.2.2.2.2.2.1))
            (leftLift (𝐓𝐋𝐔).σ (rotWord (𝐔) 𝐥𝐨 Yr) (leftLift (𝐓𝐋𝐔).σ (Rw.map 𝐥𝐨) ρ)))
          (((𝐌).leftOf ((𝐓𝐋𝐔).selWord (𝐫𝐝) (𝐡𝐫) (tselDrop tw hw).1 (leftLift (𝐓𝐋𝐔).σ (Rw.map 𝐥𝐨) ρ)) c).getD c) ≠ 0) ∧
    tw' = (tselTake tw hw).1 ++ (rotTselM (R := 𝐓𝐃) (readers := 𝐫𝐝) (𝐔) 𝐥𝐨 (𝐡𝐝) Yr
      ((𝐔).labelsToMirrors _ lab.2.2.2.2.2.1) ++ (tselDrop tw hw).1) := by
  have eT := rotTermE_dropReads (𝐔) 𝐥𝐨 (𝐡𝐝) (Lw.map 𝐥𝐨) (Rw.map 𝐥𝐨) Yr eD Q hfree
  obtain ⟨μ, hμ, hrow⟩ := plus_stationRow_eq_expr X eT (dropLab Q _ lab)
  have hc' := plus_consistent_eq_expr X eT _ μ hμ ρ hcons
  have hT : dropReads (fun i => Q (i + (1 + Expr.arity eD))) (Expr.tensor (leafIdent (𝐔).signature (Lw.map 𝐥𝐨))
      (Expr.tensor (rotCapE (𝐔) 𝐥𝐨 (𝐡𝐝) Yr) (leafIdent (𝐔).signature (Rw.map 𝐥𝐨)))) = (Expr.tensor (leafIdent (𝐔).signature (Lw.map 𝐥𝐨))
      (Expr.tensor (rotCapE (𝐔) 𝐥𝐨 (𝐡𝐝) Yr) (leafIdent (𝐔).signature (Rw.map 𝐥𝐨)))) :=
    dropReads_eq_self_of_readSlots _ _ hfree
  have h21 : μ.2.1 = dropLab (fun i => Q (i + 1)) eD lab.2.1 :=
    (prod_snd_fst_of_heq (dropLab Q _ lab) μ hμ (congrArg (Expr.Labels 𝐏 (𝐫𝐝)) hT)).symm
  have h22 : μ.2.2 = lab.2.2 := by
    have a := prod_snd_snd_of_heq (dropLab Q _ lab) μ hμ (congrArg (Expr.Labels 𝐏 (𝐫𝐝)) hT)
    exact eq_of_heq (a.symm.trans (dropLab_heq_self_of_readSlots _ _ lab.2.2 hfree))
  obtain ⟨hg, e1, -, e3⟩ := plusRotate_rule3_any X (routeTyping X) (concExtra X) Lw Rw Yr
    (dropReads (fun i => Q (i + 1)) eD) ρ c μ (tselTake tw hw).1 (tselDrop tw hw).1 (tselTake tw hw).2
    (tselDrop tw hw).2 hc' hl
  have hcap : μ.2.2.2.2.2.1 = lab.2.2.2.2.2.1 := by rw [h22]
  rw [hcap] at e3 hg
  have htw' : tw' = (tselTake tw hw).1 ++ (rotTselM (R := 𝐓𝐃) (readers := 𝐫𝐝) (𝐔) 𝐥𝐨 (𝐡𝐝) Yr
      ((𝐔).labelsToMirrors _ lab.2.2.2.2.2.1) ++ (tselDrop tw hw).1) := by
    refine tsel_eq_of_readAt ?_ hr' hr
    rw [hw', tsel_letters_append₃, (tselTake tw hw).2, hg, (tselDrop tw hw).2]
    rfl
  refine ⟨?_, e3, htw'⟩
  refine (hrow ρ tw hw c).trans ((stationRow_front_congr X _ _ (tselTake_append tw hw).symm hw _ c).trans (e1.trans ?_))
  congr 1
  · rw [hcap]
  · exact plus_stationRow_congr₂ X _ (by rw [h21]; rfl) (by rw [htw', hcap]) _ _ ρ c

/-- The station rows at equal coordinates of the readers replaced. -/
theorem plus_stationRow_dropQ {u v : List (Fin (𝐔).letters)} (e : Expr (𝐔).signature u v) (l : Expr.Labels 𝐏 (𝐫𝐝) e)
    {Q₁ Q₂ : ℕ → Bool} (hQ : Q₁ = Q₂) (ρ : Equiv.Perm 𝐕) (tw : TSel (𝐫𝐝)) (hw : tw.letters = v) (c : Fin (𝐌).blocks) :
    stationRow (𝐌𝐋) (𝐓𝐋𝐔) (𝐦𝐌) (𝐀) (𝐫𝐝) (𝐡𝐫) ρ ((𝐔).toMirrors (dropReads Q₁ e))
        ((𝐔).labelsToMirrors _ (dropLab Q₁ e l)) tw hw c =
      stationRow (𝐌𝐋) (𝐓𝐋𝐔) (𝐦𝐌) (𝐀) (𝐫𝐝) (𝐡𝐫) ρ ((𝐔).toMirrors (dropReads Q₂ e))
        ((𝐔).labelsToMirrors _ (dropLab Q₂ e l)) tw hw c := by
  subst hQ
  rfl

variable {words : List GroupWordNode}
  (hid : (r₀ : Record) → (t : PlusClosedText X Cp r₀) → PlusTextTuple X r₀ t → ℕ → Fin (textLabelCount 𝐓𝐃))
  (frZ : (r₀ : Record) → (t : PlusClosedText X Cp r₀) → PlusDiscKey X → PlusTextTuple X r₀ t → ℕ → ∀ a, Fin (𝐫𝐝 a))
  (dfl : (r₀ : Record) → (t : PlusClosedText X Cp r₀) →
    (s : Fin (plusLayout (le_refl _) (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r₀) t.hE words).starts) →
      Fin (((plusTDatum X (routeTyping X) (concExtra X)).sortFrame (le_refl _) Finset.univ).size
        ((plusLayout (le_refl _) (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r₀) t.hE words).code s)))

set_option maxHeartbeats 16000000 in
/-- **The value of the key of a pairing of a closing is a multiple of the value of the key of the paired disc**
(Lemma 14.52, Rule 3 of the fold of Lemma 14.36): at a key whose disc is the pairing `.pairing da Lw Y Rw pp` of the cap
of the port `qp`, `Y` of old letters, and at the key of `da` at the position followed by `compL` and the same station,
with the colour summands summed, when the fronts of the two keys are read at the coordinates `fvp` of their positions,
the coordinates of the paired disc are those of the pairing with the coordinates of the readers of the cap inserted,
the labels of the key are consistent at its lift and the letters of the front of the paired disc are lines, the value of
the key is `c` times the value of the key of the paired disc; `c` does not vanish when the legs of the cap agree. -/
theorem plusKeyDiscSum_close_pair {r₀ : Record} {t : PlusClosedText X Cp r₀} {k : PlusDiscKey X}
    (hex : ∃ d : PlusDiscAtData X r₀ t, d.Valid (hid r₀ t) k) {dimE : ℕ → ℕ}
    (h : PieceHyps (concreteCat X) r₀.program dimE) (hdk : PartsDen (concreteCat X) r₀.program (k.1.term (𝐊 r₀)))
    (hv : k.1.Valid (𝐊 r₀))
    {da : Disc Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X)))} {Lw Y Rw : Word}
    {pp : Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X))} {qp : ℕ × Bool}
    (hk : k.1 = .pairing da Lw Y Rw pp) (hpp : pp.expr = .cap qp) (hold : ∀ a ∈ Y, a.1 ∈ (concreteCat X).oldNames)
    (hex' : ∃ d : PlusDiscAtData X r₀ t, d.Valid (hid r₀ t) (da, k.2.1 ++ [Step.compL], k.2.2))
    {z : PlusTextTuple X r₀ t} {ℓ : PlusTextLab X r₀ t} (hz : plusLab (runWs X Cp r₀) t.hE z = some ℓ)
    (fvp : List Step → List ℕ)
    (hR : TSelReadAt (valsAt t.E (plusRootLab (runWs X Cp r₀) t.hE (hid r₀ t) z))
      (frontOfNums hex.choose.v (frZ r₀ t k z)) (fvp k.2.1))
    (hR' : TSelReadAt (valsAt t.E (plusRootLab (runWs X Cp r₀) t.hE (hid r₀ t) z))
      (frontOfNums hex'.choose.v (frZ r₀ t (da, k.2.1 ++ [Step.compL], k.2.2) z)) (fvp (k.2.1 ++ [Step.compL])))
    (hlook : ∀ {u : List (Fin (𝐔).letters)}
      (eD : Expr (𝐔).signature u (Lw.map 𝐥𝐨 ++ ((WordNode.dualWord (portWordAt (runWs X Cp r₀) qp) ++
        portWordAt (runWs X Cp r₀) qp).map 𝐥𝐨 ++ Rw.map 𝐥𝐨))) (pD : List ℕ),
      CExpr.expandVars (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r₀)
          (flatten (concreteCat X) r₀.program (da.term (𝐊 r₀))) = some (⟨u, _, eD⟩, pD) →
        ∃ m, fvp (k.2.1 ++ [Step.compL]) = (pairFront (Lw.map 𝐥𝐨).length (fvp k.2.1)
          (closeCoords (𝐔) 𝐥𝐨 (Lw.map 𝐥𝐨) (Rw.map 𝐥𝐨) (portWordAt (runWs X Cp r₀) qp) eD hex.choose.o)).take m)
    (hcons : (𝐓𝐃).LiftConsistentNode (𝐥𝐰) (𝐓𝐋𝐔).dim (𝐓𝐋𝐔).σ ((𝐓𝐋𝐔).passage (𝐥𝐰)) (𝐦𝐌) (𝐀) (𝐚𝐜𝐭) (𝐫𝐝) k.2.2.1
      ((𝐔).toMirrors (dropReads (fun i => (𝐜𝐪 r₀) (i + hex.choose.o)) hex.choose.e))
      ((𝐔).labelsToMirrors _ (dropLab (fun i => (𝐜𝐪 r₀) (i + hex.choose.o)) hex.choose.e (hex.choose.lab z))))
    (hline : ∀ a ∈ hex'.choose.v, ∀ l, (𝐌).isLine ((𝐓𝐋𝐔).lo l a)) :
    ∃ c : (routeLetters X).K.K,
      (plusKeyDiscSum X hid frZ dfl (fun r₀ _ => 𝐜𝐪 r₀) r₀ t k (words := words)).val ℓ =
        c • (plusKeyDiscSum X hid frZ dfl (fun r₀ _ => 𝐜𝐪 r₀) r₀ t (da, k.2.1 ++ [Step.compL], k.2.2)
          (words := words)).val ℓ ∧
      (LegsAgree (plusLoopCaps X (routeTyping X) (concExtra X))
          (leftLift (𝐓𝐋𝐔).σ (Rw.map 𝐥𝐨) k.2.2.1) ((portWordAt (runWs X Cp r₀) qp).map 𝐥𝐨).reverse
          ((𝐓𝐋𝐔).selWord (𝐫𝐝) (𝐡𝐫)
            (((frontOfNums hex'.choose.v (frZ r₀ t (da, k.2.1 ++ [Step.compL], k.2.2) z)).drop
              (Lw.map 𝐥𝐨).length).take ((WordNode.dualWord (portWordAt (runWs X Cp r₀) qp) ++
                portWordAt (runWs X Cp r₀) qp).map 𝐥𝐨).length)
            (leftLift (𝐓𝐋𝐔).σ ((WordNode.dualWord (portWordAt (runWs X Cp r₀) qp) ++
              portWordAt (runWs X Cp r₀) qp).map 𝐥𝐨) (leftLift (𝐓𝐋𝐔).σ (Rw.map 𝐥𝐨) k.2.2.1)))
          (((𝐌).leftOf ((𝐓𝐋𝐔).selWord (𝐫𝐝) (𝐡𝐫) ((frontOfNums hex.choose.v (frZ r₀ t k z)).drop (Lw.map 𝐥𝐨).length)
            (leftLift (𝐓𝐋𝐔).σ (Rw.map 𝐥𝐨) k.2.2.1)) k.2.2.2).getD k.2.2.2) → c ≠ 0) := by
  obtain ⟨u, eD, pD, hD, hE, hfree, -⟩ :=
    plusKey_close_colourFree X (hid r₀ t) h hdk hv hk hpp hold hex.choose hex.choose_spec
  obtain ⟨m, hm⟩ := hlook eD pD hD
  rw [plusKeyDiscSum_val_of X hid frZ dfl (fun r₀ _ => 𝐜𝐪 r₀) hex hz,
    plusKeyDiscSum_val_of X hid frZ dfl (fun r₀ _ => 𝐜𝐪 r₀) hex' hz]
  have hsp := hex.choose_spec
  have hsp' := hex'.choose_spec
  generalize hex.choose = d at *
  generalize hex'.choose = d' at *
  obtain ⟨du, dv, de, dps, dW, dob, dlab⟩ := d
  obtain ⟨du', dv', de', dps', dW', dob', dlab'⟩ := d'
  have h1 := congrArg Sigma.fst hE
  simp only at h1
  subst h1
  obtain ⟨-, h2⟩ := Sigma.mk.inj_iff.mp hE
  have h2' := eq_of_heq h2
  have h3 := congrArg Sigma.fst h2'
  simp only at h3
  subst h3
  obtain ⟨-, h4⟩ := Sigma.mk.inj_iff.mp h2'
  have h4' := eq_of_heq h4
  subst h4'
  -- the paired disc stands at the position followed by `compL`
  have hsub : subAt (closeTermE (𝐔) 𝐥𝐨 (𝐡𝐝) (Lw.map 𝐥𝐨) (Rw.map 𝐥𝐨) (portWordAt (runWs X Cp r₀) qp) eD) dlab
      [Step.compL] = some ⟨_, _, eD, fun z => (dlab z).2.1⟩ :=
    subAt_nil (Z := PlusTextTuple X r₀ t) eD (fun z => (dlab z).2.1)
  have hin := DiscAt.of_subAt (𝐓𝐋𝐔).σ [Step.compL] _ dlab (leftLift (𝐓𝐋𝐔).σ dW 1) eD _ hsub
  have htr := DiscAt.trans hin hsp.2
  obtain ⟨hs, -, ho, -⟩ := DiscAt.unique htr hsp'.2
  have g1 := congrArg Sigma.fst hs
  simp only at g1
  subst g1
  obtain ⟨-, g2⟩ := Sigma.mk.inj_iff.mp hs
  have g2' := eq_of_heq g2
  have g3 := congrArg Sigma.fst g2'
  simp only at g3
  subst g3
  obtain ⟨-, g4⟩ := Sigma.mk.inj_iff.mp g2'
  have g4' := eq_of_heq g4
  have g5 := congrArg Sigma.fst g4'
  simp only at g5
  subst g5
  obtain ⟨-, g6⟩ := Sigma.mk.inj_iff.mp g4'
  have g6' := eq_of_heq g6
  subst g6'
  subst ho
  -- the numbers of the front of the paired disc
  set tw := frontOfNums (Lw.map 𝐥𝐨 ++ ([] ++ Rw.map 𝐥𝐨)) (frZ r₀ t k z) with htwdef
  have hw : tw.letters = Lw.map 𝐥𝐨 ++ ([] ++ Rw.map 𝐥𝐨) := frontOfNums_letters _ _
  have hcapR := closeTermE_reads_at (𝐔) 𝐥𝐨 (𝐡𝐝) (Lw.map 𝐥𝐨) (Rw.map 𝐥𝐨) (portWordAt (runWs X Cp r₀) qp) eD (dlab z) (hsp.2.labShift z)
  have hout : TSelReadAt (valsAt t.E (plusRootLab (runWs X Cp r₀) t.hE (hid r₀ t) z))
      ((tselTake tw hw).1 ++ (tselDrop tw hw).1) (fvp k.2.1) := by
    rw [tselTake_append]; exact hR
  have hin' := pairFront_readAt hout hcapR
  have hlen : (tselTake tw hw).1.length = (Lw.map 𝐥𝐨).length := by
    have := congrArg List.length (tselTake tw hw).2
    simpa [TSel.letters] using this
  rw [hlen] at hin'
  have hlk : fvp (k.2.1 ++ [Step.compL]) = pairFront (Lw.map 𝐥𝐨).length (fvp k.2.1)
      (closeCoords (𝐔) 𝐥𝐨 (Lw.map 𝐥𝐨) (Rw.map 𝐥𝐨) (portWordAt (runWs X Cp r₀) qp) eD dob) := by
    dsimp only at hm
    rw [hm]
    apply List.take_of_length_le
    have e1 := TSelReadAt.length_eq hR'
    have e2 := TSelReadAt.length_eq hin'
    rw [hm, List.length_take] at e1
    rw [frontOfNums_length] at e1
    have e3 := congrArg List.length (tselTake tw hw).2
    have e4 := congrArg List.length (tselDrop tw hw).2
    have e5 := congrArg List.length (letters_tselOfReads (R := 𝐓𝐃) (S := (𝐔).signature) (readers := 𝐫𝐝) _
      (dlab z).2.2.2.2.2.1.2.1)
    simp only [TSel.letters, List.length_map, List.length_append, List.nil_append] at e1 e2 e3 e4 e5 ⊢
    omega
  rw [← hlk] at hin'
  have htw' : frontOfNums (Lw.map 𝐥𝐨 ++ ((WordNode.dualWord (portWordAt (runWs X Cp r₀) qp) ++ (portWordAt (runWs X Cp r₀) qp)).map 𝐥𝐨 ++ Rw.map 𝐥𝐨))
      (frZ r₀ t (da, k.2.1 ++ [Step.compL], k.2.2) z) =
      (tselTake tw hw).1 ++ (tselOfReads _ (dlab z).2.2.2.2.2.1.2.1 ++ (tselDrop tw hw).1) := by
    refine tsel_eq_of_readAt ?_ hR' hin'
    rw [frontOfNums_letters, tsel_letters_append₃, (tselTake tw hw).2, letters_tselOfReads, (tselDrop tw hw).2]
    rfl
  obtain ⟨e1, e2⟩ := plus_close_pair_rows X Lw Rw (portWordAt (runWs X Cp r₀) qp) eD (fun i => (𝐜𝐪 r₀) (i + dob)) hfree (dlab z) k.2.2.1 k.2.2.2
    tw hw _ (frontOfNums_letters _ _) htw' hcons hline
  refine ⟨_, e1.trans ?_, fun hL => e2 ?_⟩
  · congr 1
    refine plus_stationRow_dropQ X eD (dlab z).2.1 (funext fun i => ?_) _ _ _ _
    show (𝐜𝐪 r₀) (i + 1 + dob) = (𝐜𝐪 r₀) (i + ((pathWO eD []).2 + 1 + dob))
    rw [pathWO_nil_at]
    congr 1
    omega
  · have hd : (tselDrop tw hw).1 = tw.drop (Lw.map 𝐥𝐨).length := rfl
    have hc : tselOfReads _ (dlab z).2.2.2.2.2.1.2.1 =
        (((frontOfNums (Lw.map 𝐥𝐨 ++ ((WordNode.dualWord (portWordAt (runWs X Cp r₀) qp) ++ (portWordAt (runWs X Cp r₀) qp)).map 𝐥𝐨 ++ Rw.map 𝐥𝐨))
          (frZ r₀ t (da, k.2.1 ++ [Step.compL], k.2.2) z)).drop (Lw.map 𝐥𝐨).length).take
            ((WordNode.dualWord (portWordAt (runWs X Cp r₀) qp) ++ (portWordAt (runWs X Cp r₀) qp)).map 𝐥𝐨).length) := by
      rw [htw', ← hlen, List.drop_left]
      have hl2 : (tselOfReads _ (dlab z).2.2.2.2.2.1.2.1).length = ((WordNode.dualWord (portWordAt (runWs X Cp r₀) qp) ++ (portWordAt (runWs X Cp r₀) qp)).map 𝐥𝐨).length := by
        have := congrArg List.length (letters_tselOfReads (R := 𝐓𝐃) _ (dlab z).2.2.2.2.2.1.2.1)
        simpa [TSel.letters] using this
      rw [← hl2, List.take_left]
    rw [hd, hc]
    exact hL

set_option maxHeartbeats 16000000 in
/-- **The value of the key of a pairing of a rotation is a multiple of the value of the key of the paired disc**
(Lemma 14.52, Rule 3 of the fold of Lemma 14.36): at a key whose disc is the pairing `.pairing da Lw Y Rw pp` of the cap
of the leaf ports of the listed string `Yr`, `Y` of old letters, and at the key of `da` at the position followed by `compL` and the same station,
with the colour summands summed, when the fronts of the two keys are read at the coordinates `fvp` of their positions,
the coordinates of the paired disc are those of the pairing with the coordinates of the readers of the cap inserted,
the labels of the key are consistent at its lift and the letters of the front of the paired disc are lines, the value of
the key is `c` times the value of the key of the paired disc; `c` does not vanish when the legs of the cap agree. -/
theorem plusKeyDiscSum_rotate_pair {r₀ : Record} {t : PlusClosedText X Cp r₀} {k : PlusDiscKey X}
    (hex : ∃ d : PlusDiscAtData X r₀ t, d.Valid (hid r₀ t) k) {dimE : ℕ → ℕ}
    (h : PieceHyps (concreteCat X) r₀.program dimE) (hdk : PartsDen (concreteCat X) r₀.program (k.1.term (𝐊 r₀)))
    (hv : k.1.Valid (𝐊 r₀))
    {da : Disc Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X)))} {Lw Y Rw Yr : Word}
    {pp : Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X))}
    (hk : k.1 = .pairing da Lw Y Rw pp)
    (hpp : pp.expr = (concreteCat X).capPorts r₀.program (Section14Composite.leafPorts (concreteCat X) r₀.program Yr))
    (hYr : (concreteCat X).Listed Yr) (hold : ∀ a ∈ Y, a.1 ∈ (concreteCat X).oldNames)
    (hex' : ∃ d : PlusDiscAtData X r₀ t, d.Valid (hid r₀ t) (da, k.2.1 ++ [Step.compL], k.2.2))
    {z : PlusTextTuple X r₀ t} {ℓ : PlusTextLab X r₀ t} (hz : plusLab (runWs X Cp r₀) t.hE z = some ℓ)
    (fvp : List Step → List ℕ)
    (hR : TSelReadAt (valsAt t.E (plusRootLab (runWs X Cp r₀) t.hE (hid r₀ t) z))
      (frontOfNums hex.choose.v (frZ r₀ t k z)) (fvp k.2.1))
    (hR' : TSelReadAt (valsAt t.E (plusRootLab (runWs X Cp r₀) t.hE (hid r₀ t) z))
      (frontOfNums hex'.choose.v (frZ r₀ t (da, k.2.1 ++ [Step.compL], k.2.2) z)) (fvp (k.2.1 ++ [Step.compL])))
    (hlook : ∀ {u : List (Fin (𝐔).letters)}
      (eD : Expr (𝐔).signature u (Lw.map 𝐥𝐨 ++ (rotWord (𝐔) 𝐥𝐨 Yr ++ Rw.map 𝐥𝐨))) (pD : List ℕ),
      CExpr.expandVars (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r₀)
          (flatten (concreteCat X) r₀.program (da.term (𝐊 r₀))) = some (⟨u, _, eD⟩, pD) →
        ∃ m, fvp (k.2.1 ++ [Step.compL]) = (pairFront (Lw.map 𝐥𝐨).length (fvp k.2.1)
          (rotTermCoords (𝐔) 𝐥𝐨 (𝐡𝐝) (Lw.map 𝐥𝐨) (Rw.map 𝐥𝐨) Yr eD hex.choose.o)).take m)
    (hcons : (𝐓𝐃).LiftConsistentNode (𝐥𝐰) (𝐓𝐋𝐔).dim (𝐓𝐋𝐔).σ ((𝐓𝐋𝐔).passage (𝐥𝐰)) (𝐦𝐌) (𝐀) (𝐚𝐜𝐭) (𝐫𝐝) k.2.2.1
      ((𝐔).toMirrors (dropReads (fun i => (𝐜𝐪 r₀) (i + hex.choose.o)) hex.choose.e))
      ((𝐔).labelsToMirrors _ (dropLab (fun i => (𝐜𝐪 r₀) (i + hex.choose.o)) hex.choose.e (hex.choose.lab z))))
    (hline : ∀ a ∈ hex'.choose.v, ∀ l, (𝐌).isLine ((𝐓𝐋𝐔).lo l a)) :
    ∃ c : (routeLetters X).K.K,
      (plusKeyDiscSum X hid frZ dfl (fun r₀ _ => 𝐜𝐪 r₀) r₀ t k (words := words)).val ℓ =
        c • (plusKeyDiscSum X hid frZ dfl (fun r₀ _ => 𝐜𝐪 r₀) r₀ t (da, k.2.1 ++ [Step.compL], k.2.2)
          (words := words)).val ℓ ∧
      (LegsAgree (plusLoopCaps X (routeTyping X) (concExtra X))
          (leftLift (𝐓𝐋𝐔).σ (Rw.map 𝐥𝐨) k.2.2.1) (Yr.map 𝐥𝐨).reverse
          ((𝐓𝐋𝐔).selWord (𝐫𝐝) (𝐡𝐫)
            (((frontOfNums hex'.choose.v (frZ r₀ t (da, k.2.1 ++ [Step.compL], k.2.2) z)).drop
              (Lw.map 𝐥𝐨).length).take (rotWord (𝐔) 𝐥𝐨 Yr).length)
            (leftLift (𝐓𝐋𝐔).σ (rotWord (𝐔) 𝐥𝐨 Yr) (leftLift (𝐓𝐋𝐔).σ (Rw.map 𝐥𝐨) k.2.2.1)))
          (((𝐌).leftOf ((𝐓𝐋𝐔).selWord (𝐫𝐝) (𝐡𝐫) ((frontOfNums hex.choose.v (frZ r₀ t k z)).drop (Lw.map 𝐥𝐨).length)
            (leftLift (𝐓𝐋𝐔).σ (Rw.map 𝐥𝐨) k.2.2.1)) k.2.2.2).getD k.2.2.2) → c ≠ 0) := by
  obtain ⟨u, eD, pD, hD, hE, hfree, -⟩ :=
    plusKey_rotate_colourFree X (hid r₀ t) h hdk hv hk hpp hYr hold hex.choose hex.choose_spec
  obtain ⟨m, hm⟩ := hlook eD pD hD
  rw [plusKeyDiscSum_val_of X hid frZ dfl (fun r₀ _ => 𝐜𝐪 r₀) hex hz,
    plusKeyDiscSum_val_of X hid frZ dfl (fun r₀ _ => 𝐜𝐪 r₀) hex' hz]
  have hsp := hex.choose_spec
  have hsp' := hex'.choose_spec
  generalize hex.choose = d at *
  generalize hex'.choose = d' at *
  obtain ⟨du, dv, de, dps, dW, dob, dlab⟩ := d
  obtain ⟨du', dv', de', dps', dW', dob', dlab'⟩ := d'
  have h1 := congrArg Sigma.fst hE
  simp only at h1
  subst h1
  obtain ⟨-, h2⟩ := Sigma.mk.inj_iff.mp hE
  have h2' := eq_of_heq h2
  have h3 := congrArg Sigma.fst h2'
  simp only at h3
  subst h3
  obtain ⟨-, h4⟩ := Sigma.mk.inj_iff.mp h2'
  have h4' := eq_of_heq h4
  subst h4'
  have hsub : subAt (rotTermE (𝐔) 𝐥𝐨 (𝐡𝐝) (Lw.map 𝐥𝐨) (Rw.map 𝐥𝐨) Yr eD) dlab
      [Step.compL] = some ⟨_, _, eD, fun z => (dlab z).2.1⟩ :=
    subAt_nil (Z := PlusTextTuple X r₀ t) eD (fun z => (dlab z).2.1)
  have hin := DiscAt.of_subAt (𝐓𝐋𝐔).σ [Step.compL] _ dlab (leftLift (𝐓𝐋𝐔).σ dW 1) eD _ hsub
  have htr := DiscAt.trans hin hsp.2
  obtain ⟨hs, -, ho, -⟩ := DiscAt.unique htr hsp'.2
  have g1 := congrArg Sigma.fst hs
  simp only at g1
  subst g1
  obtain ⟨-, g2⟩ := Sigma.mk.inj_iff.mp hs
  have g2' := eq_of_heq g2
  have g3 := congrArg Sigma.fst g2'
  simp only at g3
  subst g3
  obtain ⟨-, g4⟩ := Sigma.mk.inj_iff.mp g2'
  have g4' := eq_of_heq g4
  have g5 := congrArg Sigma.fst g4'
  simp only at g5
  subst g5
  obtain ⟨-, g6⟩ := Sigma.mk.inj_iff.mp g4'
  have g6' := eq_of_heq g6
  subst g6'
  subst ho
  set tw := frontOfNums (Lw.map 𝐥𝐨 ++ ([] ++ Rw.map 𝐥𝐨)) (frZ r₀ t k z) with htwdef
  have hw : tw.letters = Lw.map 𝐥𝐨 ++ ([] ++ Rw.map 𝐥𝐨) := frontOfNums_letters _ _
  have hcapR := rotTermE_reads_at (𝐔) 𝐥𝐨 (𝐡𝐝) (Lw.map 𝐥𝐨) (Rw.map 𝐥𝐨) Yr eD (dlab z) (hsp.2.labShift z)
  have hout : TSelReadAt (valsAt t.E (plusRootLab (runWs X Cp r₀) t.hE (hid r₀ t) z))
      ((tselTake tw hw).1 ++ (tselDrop tw hw).1) (fvp k.2.1) := by
    rw [tselTake_append]; exact hR
  have hin' := pairFront_readAt hout hcapR
  have hlen : (tselTake tw hw).1.length = (Lw.map 𝐥𝐨).length := by
    have := congrArg List.length (tselTake tw hw).2
    simpa [TSel.letters] using this
  rw [hlen] at hin'
  have hlk : fvp (k.2.1 ++ [Step.compL]) = pairFront (Lw.map 𝐥𝐨).length (fvp k.2.1)
      (rotTermCoords (𝐔) 𝐥𝐨 (𝐡𝐝) (Lw.map 𝐥𝐨) (Rw.map 𝐥𝐨) Yr eD dob) := by
    dsimp only at hm
    rw [hm]
    apply List.take_of_length_le
    have e1 := TSelReadAt.length_eq hR'
    have e2 := TSelReadAt.length_eq hin'
    rw [hm, List.length_take] at e1
    rw [frontOfNums_length] at e1
    have e3 := congrArg List.length (tselTake tw hw).2
    have e4 := congrArg List.length (tselDrop tw hw).2
    have e5 := TSelReadAt.length_eq hcapR
    have e6 : (rotWord (𝐔) 𝐥𝐨 Yr).length = 2 * Yr.length := by
      rw [rotWord_eq]; simp [WordNode.dualWord]; omega
    simp only [rotTermCoords, List.length_map] at e5
    have e7 := e5.trans (length_rotCoords (𝐔) 𝐥𝐨 (𝐡𝐝) Yr)
    clear e5
    simp only [TSel.letters, List.length_map, List.length_append, List.nil_append, e6] at e1 e2 e3 e4 ⊢
    omega
  rw [← hlk] at hin'
  obtain ⟨e1, e2, htw'⟩ := plus_rotate_pair_rows X Lw Rw Yr eD (fun i => (𝐜𝐪 r₀) (i + dob)) hfree (dlab z)
    k.2.2.1 k.2.2.2 tw hw _ (frontOfNums_letters _ _) _ _ hR' hin' hcons hline
  refine ⟨_, e1.trans ?_, fun hL => e2 ?_⟩
  · congr 1
    refine plus_stationRow_dropQ X eD (dlab z).2.1 (funext fun i => ?_) _ _ _ _
    show (𝐜𝐪 r₀) (i + 1 + dob) = (𝐜𝐪 r₀) (i + ((pathWO eD []).2 + 1 + dob))
    rw [pathWO_nil_at]
    congr 1
    omega
  · have hd : (tselDrop tw hw).1 = tw.drop (Lw.map 𝐥𝐨).length := rfl
    have hl2 : (rotTselM (R := 𝐓𝐃) (readers := 𝐫𝐝) (𝐔) 𝐥𝐨 (𝐡𝐝) Yr
        ((𝐔).labelsToMirrors _ (dlab z).2.2.2.2.2.1)).length = (rotWord (𝐔) 𝐥𝐨 Yr).length := by
      have h3 := congrArg List.length (frontOfNums_letters (Lw.map 𝐥𝐨 ++ (rotWord (𝐔) 𝐥𝐨 Yr ++ Rw.map 𝐥𝐨))
        (frZ r₀ t (da, k.2.1 ++ [Step.compL], k.2.2) z))
      rw [htw'] at h3
      have h4 := congrArg List.length (tselDrop tw hw).2
      have hl' := hlen
      simp only [TSel.letters, List.map_append, List.length_append, List.length_map, List.nil_append] at h3 h4 hl'
      omega
    have hc : rotTselM (R := 𝐓𝐃) (readers := 𝐫𝐝) (𝐔) 𝐥𝐨 (𝐡𝐝) Yr ((𝐔).labelsToMirrors _ (dlab z).2.2.2.2.2.1) =
        (((frontOfNums (Lw.map 𝐥𝐨 ++ (rotWord (𝐔) 𝐥𝐨 Yr ++ Rw.map 𝐥𝐨))
          (frZ r₀ t (da, k.2.1 ++ [Step.compL], k.2.2) z)).drop (Lw.map 𝐥𝐨).length).take
            (rotWord (𝐔) 𝐥𝐨 Yr).length) := by
      rw [htw', ← hlen, List.drop_left, ← hl2, List.take_left]
    rw [hd, hc]
    exact hL

end SymPlGH.Paper.Section14Record
