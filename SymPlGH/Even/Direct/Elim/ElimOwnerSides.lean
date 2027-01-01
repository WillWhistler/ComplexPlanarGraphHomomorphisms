module

public import SymPlGH.Even.Direct.Elim.ElimOwnerState
public import SymPlGH.Even.Direct.Elim.ElimFrameTyping

/-!
# The sides of the atoms of an owner typed by the values of its ends

Lemmas 14.34 and 14.37, at the typed datum (Lemma 14.37).

The sides of the atoms of a recipe are typed (`SidesTypedH`) when the segments of the source and of the target word of
every coupon, and of the two halves of the source of every cap, are typed from the lifts of their words with the
members the recipe threads to them. Read at the leaves at twist one, the members threaded to the atoms are the values
of their ends (`memOut_flow`), the multipliers being one there, so the sides are typed when every end of every letter is
typed by its value (`sidesTypedH_of_ends`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Record.EvenProg
open PlanarCounting.Statement (ExactFieldPresentation)

local notation "Recipe" => SymPlGH.Record.Direct.Expr

section Sides

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H) (lo : Letter → Fin R₀.letters) (st : ℕ × ℕ → H × Fin R₀.letters)
  (tw : ℕ → H) (P : DecoProgram) (X : CompressedExpansion R₀.signature) (NT : NodeTables R₀.signature)
  (ws : WordProgram) (ra : ℕ → ℕ) (cutsAt : ℕ → List (ℕ × ℕ × ℕ × ℕ)) (segs : ℕ → List (ℕ × Bool × Bool × ℕ))
  (cw cv : ℕ → List AccTerm)

/-- **The segments of a list typed from the lift `l`** with the members `ms` read by `ev`: every segment with a member
at its running lift. -/
def SegsTypedH (ev : AccTerm → H) (l : H) (S : List (ℕ × Bool × Bool × ℕ)) (ms : List AccTerm) : Prop :=
  ∀ i < S.length, i < ms.length → SegTyped T lo st tw P (segPairs S) l i (ev (ms.getD i .one))

/-- **The sides of the atoms of a recipe typed** at the right lift `ρ` Lemma 14.37: the source and the target
word of every coupon from the left lifts of the words, the dual half of the source of a cap from the right lift and its
word from the left lift of the word, the first arm of a tensor product at the left lift of the output of the second. -/
def SidesTypedH (ev : AccTerm → H) : H → Recipe → ℕ → ℕ → List AccTerm → Prop
  | ρ, .coupon l s t, offW, offV, ms =>
      SegsTypedH T lo st tw P ev (leftLift T.σ ((ws.word (ra s)).map lo) ρ) (segs (ra s)) ms ∧
        SegsTypedH T lo st tw P ev (leftLift T.σ ((ws.word (ra t)).map lo) ρ) (segs (ra t))
          (if NT.listOne l then cw (offW + inWords NT ws l (ra s) (ra t)) else cv offV)
  | _, .identity _, _, _, _ => True
  | _, .cup _, _, _, _ => True
  | ρ, .cap w, _, _, ms =>
      SegsTypedH T lo st tw P ev ρ (dualSegs (segs (ra w))) (ms.take (segs (ra w)).length) ∧
        SegsTypedH T lo st tw P ev (leftLift T.σ ((ws.word (ra w)).map lo) ρ) (segs (ra w))
          (ms.drop (segs (ra w)).length)
  | ρ, .comp f g, offW, offV, ms =>
      SidesTypedH ev ρ f offW offV ms ∧
        SidesTypedH ev ρ g (offW + wordCount (recipeC NT ws ra cutsAt f)) (offV + nVars (recipeC NT ws ra cutsAt f))
          (memOut NT ws ra cutsAt segs cw cv f offW offV ms)
  | ρ, .tensor f g, offW, offV, ms =>
      SidesTypedH ev (leftLift T.σ (outLettersC X ws (recipeC NT ws ra cutsAt g)) ρ) f offW offV
          (armIn NT ws ra cutsAt segs f g offV ms) ∧
        SidesTypedH ev ρ g (offW + wordCount (recipeC NT ws ra cutsAt f)) (offV + nVars (recipeC NT ws ra cutsAt f))
          (ms.drop (f.segSrc segs ra).length)

variable {T lo st tw P}

omit [Group H] in
/-- The entry of a prefix at an index inside it is the entry of the list. -/
theorem listGetD_take_of_lt {α : Type} (l : List α) {n i : ℕ} (h : i < n) (d : α) :
    (l.take n).getD i d = l.getD i d := by
  simp [List.getD_eq_getElem?_getD, h]

omit [Group H] in
/-- The entry of a suffix at `i` is the entry of the list at `n + i`. -/
theorem listGetD_drop {α : Type} (l : List α) (n i : ℕ) (d : α) : (l.drop n).getD i d = l.getD (n + i) d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_drop]

omit [Group H] in
/-- The pairs of a list of segments at a place. -/
theorem getD_segPairs (S : List (ℕ × Bool × Bool × ℕ)) {i : ℕ} (hi : i < S.length) :
    (segPairs S).getD i (0, false) = ((S.getD i (0, false, false, 0)).1, (S.getD i (0, false, false, 0)).2.1) := by
  rw [List.getD_eq_getElem _ _ (by simpa [segPairs] using hi), List.getD_eq_getElem _ _ hi]
  simp [segPairs]

/-- **A segment of a list of one-letter segments spelling a word is typed at the lift before its place.** -/
theorem segTyped_spelled {S : List (ℕ × Bool × Bool × ℕ)} (hone : ∀ s ∈ S, P.len s.1 = 1)
    {W : List (Fin R₀.letters)} (hsp : segsLetters lo P (segPairs S) = W) (l : H) (i : ℕ) (h : H) :
    SegTyped T lo st tw P (segPairs S) l i h ↔
      TypesPort T lo st tw P ((segPairs S).getD i (0, false)) (wordPerm T.σ (W.take i) * l * h) := by
  unfold SegTyped
  rw [segsLetters_take_one lo P S hone i, hsp]

/-- **A letter node whose start reader reads the sort of its letter at every lift is typed at every
twist** (Lemma 14.37, at the rails, on whose letters the lifts act trivially). -/
theorem typesPort_letterNode_of_sorts {j : ℕ} {p : Letter × (ℕ × ℕ)} (hj : P.node j = .letter p)
    (h : ∀ v : H, RT.letterSort (T.lo v (st p.2).2) = RT.letterSort (T.lo 1 (lo p.1))) (b : Bool) (u : H) :
    TypesPort T lo st tw P (j, b) u := by
  unfold TypesPort
  split_ifs <;> (rw [TypesNode, hj]; exact h _)

end Sides

section Flow

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  {T : LiftedLetters RT R₀.letters H} {X : CompressedExpansion R₀.signature} {ws : WordProgram}
  {NT : NodeTables R₀.signature} {ra : ℕ → ℕ} {cutsAt : ℕ → List (ℕ × ℕ × ℕ × ℕ)}
  {st : ℕ × ℕ → H × Fin R₀.letters} {tw : ℕ → H} {P : DecoProgram} {segs : ℕ → List (ℕ × Bool × Bool × ℕ)}
  {mem : ℕ × Bool × Bool × ℕ → AccTerm} {cw cv : ℕ → List AccTerm} {ws0 : WordProgram}

/-- **The sides of the atoms of a recipe are typed by the values of its ends** (Lemmas 14.34 and 14.37): read at the
leaves at `lf` and the frames at `ν`, when every end of every letter is typed by its value, the members at the source
are the values of the source ends brought back by the multipliers and the values are carried by the flow, the segments
of the words being one letter each and spelling their words. -/
theorem sidesTypedH_of_ends (hmate : ∀ x, T.σ (X.letterOf (dualLetter x)) = (T.σ (X.letterOf x))⁻¹)
    (val : (ℕ × ℕ) × Bool → AccTerm) (ν lf : ℕ → H) :
    ∀ (r : Recipe) (ρ : H) (offW offV : ℕ) (ms : List AccTerm), r.addresses.Nodup → r.Typed ws0 →
      (∀ a ∈ r.addresses, (ws.word (ra a)).length = (ws0.word a).length) →
      (∀ a ∈ r.addresses, (segs (ra a)).length = (ws0.word a).length) →
      (∀ a ∈ r.addresses, (segDecoWord P (segs (ra a))).map Prod.fst = ws.word (ra a)) →
      (∀ a ∈ r.addresses, ∀ s ∈ segs (ra a), P.len s.1 = 1) →
      RecipeWordsC X ws NT ra cutsAt r →
      CreatorsAt NT ws ra cutsAt segs mem cw cv r offW offV →
      FlowLaws NT ws ra cutsAt segs mem ws0 val r offV →
      ms.length = (r.srcPos ws0).length →
      (∀ i < (r.srcPos ws0).length, AccSame (ms.getD i .one)
        (.mul (.inv (srcMult NT ws ra cutsAt segs r offV i)) (val ((Expr.srcEnds ws0 r).getD i ((0, 0), false))))) →
      (∀ (x : ℕ × ℕ) (b : Bool), x.1 ∈ r.addresses → x.2 < (ws0.word x.1).length →
        TypesPort T X.letterOf st tw P (endPort ra segs r (x, b))
          (endLift T X ws NT ra cutsAt r ρ (x, b) * (val (x, b)).eval lf ν)) →
      SidesTypedH T X.letterOf st tw P X NT ws ra cutsAt segs cw cv (fun m => m.eval lf ν) ρ r offW offV ms
  | .coupon l s t, ρ, offW, offV, ms, hnd, hT, hlenW, hlen, hsp, hone, hwc, hC, hF, hms, hin, hend => by
      have hst : s ≠ t := by
        intro e
        simp [Expr.addresses, e] at hnd
      have hsA : s ∈ (Expr.coupon l s t).addresses := by simp [Expr.addresses]
      have htA : t ∈ (Expr.coupon l s t).addresses := by simp [Expr.addresses]
      have hspS : segsLetters X.letterOf P (segPairs (segs (ra s))) = (ws.word (ra s)).map X.letterOf := by
        rw [segsLetters_segPairs, hsp s hsA]
      have hspT : segsLetters X.letterOf P (segPairs (segs (ra t))) = (ws.word (ra t)).map X.letterOf := by
        rw [segsLetters_segPairs, hsp t htA]
      obtain ⟨hlo, hfo⟩ := memOut_flow NT ws ra cutsAt segs mem cw cv ws0 val (.coupon l s t) offW offV ms hT hlen hC
        hF hms hin
      refine ⟨fun i hi him => ?_, fun k hk hkm => ?_⟩
      · rw [segTyped_spelled (hone s hsA) hspS]
        have hi0 : i < (ws0.word s).length := hlen s hsA ▸ hi
        have hk : i < ((Expr.coupon l s t).srcPos ws0).length := by
          simpa [Expr.srcPos, Expr.length_posWord] using hi0
        have hv := hin i hk H lf ν
        rw [srcEnds_coupon_getD ws0 l s t i hi0] at hv
        simp only [srcMult, AccTerm.eval, inv_one, one_mul] at hv
        have he := hend (s, i) false hsA hi0
        simp only [endPort, endDual, Bool.false_eq_true, ↓reduceIte, endLift, hst] at he
        dsimp only
        rw [getD_segPairs _ hi, hv]
        convert he using 2
        rfl
      · rw [segTyped_spelled (hone t htA) hspT]
        have hk0 : k < (ws0.word t).length := hlen t htA ▸ hk
        have hkt : k < ((Expr.coupon l s t).tgtPos ws0).length := by
          simpa [Expr.tgtPos, Expr.length_posWord] using hk0
        have hout : (if NT.listOne l then cw (offW + inWords NT ws l (ra s) (ra t)) else cv offV) =
            memOut NT ws ra cutsAt segs cw cv (.coupon l s t) offW offV ms := by
          cases hL : NT.listOne l
          · obtain ⟨j, hj⟩ := hF.1.resolve_left (by simp [hL])
            simp [memOut, hL, hj]
          · simp [memOut, hL]
        have hv := hfo k hkt H lf ν
        rw [tgtEnds_coupon_getD ws0 l s t k hk0] at hv
        have he := hend (t, k) true htA hk0
        simp only [endPort, endDual, Bool.false_eq_true, ↓reduceIte, endLift] at he
        dsimp only
        rw [getD_segPairs _ hk, hout, hv]
        convert he using 2
        rfl
  | .identity _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => trivial
  | .cup _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => trivial
  | .cap w, ρ, offW, offV, ms, hnd, hT, hlenW, hlen, hsp, hone, hwc, hC, hF, hms, hin, hend => by
      have hwA : w ∈ (Expr.cap w).addresses := by simp [Expr.addresses]
      have hn := hlen w hwA
      have hnW := hlenW w hwA
      have hspW : segsLetters X.letterOf P (segPairs (segs (ra w))) = (ws.word (ra w)).map X.letterOf := by
        rw [segsLetters_segPairs, hsp w hwA]
      have hspD : segsLetters X.letterOf P (segPairs (dualSegs (segs (ra w)))) =
          (WordNode.dualWord (ws.word (ra w))).map X.letterOf := by
        rw [segsLetters_segPairs, segDecoWord_dualSegs_letters, hsp w hwA]
      have honeD : ∀ s ∈ dualSegs (segs (ra w)), P.len s.1 = 1 := by
        intro s hs
        simp only [dualSegs, List.mem_reverse, List.mem_map] at hs
        obtain ⟨s', hs', rfl⟩ := hs
        exact hone w hwA s' hs'
      have hsrcL : ((Expr.cap w).srcPos ws0).length = 2 * (ws0.word w).length := by
        simp only [Expr.srcPos, List.length_append, List.length_map, List.length_reverse, Expr.length_posWord]
        omega
      refine ⟨fun k hk hkm => ?_, fun j hj hjm => ?_⟩
      · rw [segTyped_spelled honeD hspD]
        have hkS : k < (segs (ra w)).length := by simpa [dualSegs] using hk
        have hk0 : k < (ws0.word w).length := hn ▸ hkS
        have hv := hin k (by rw [hsrcL]; omega) H lf ν
        rw [srcEnds_cap_getD ws0 (by omega : k < 2 * (ws0.word w).length)] at hv
        simp only [hk0, ↓reduceIte, srcMult, AccTerm.eval, inv_one, one_mul] at hv
        have he := hend (w, (ws0.word w).length - 1 - k) true hwA (by show _ < (ws0.word w).length; omega)
        simp only [endPort, endDual, ↓reduceIte, endLift] at he
        have hidx : (ws.word (ra w)).length - 1 - ((ws0.word w).length - 1 - k) = k := by omega
        rw [hidx] at he
        dsimp only
        rw [listGetD_take_of_lt _ (by omega), getD_segPairs _ hk, getD_dualSegs _ hkS, hv]
        rw [show (segs (ra w)).length - 1 - k = (ws0.word w).length - 1 - k by omega]
        convert he using 2
        unfold placeLift
        rw [show inLettersC X ws (CExpr.cap (ra w, false) : CExpr R₀.signature) =
          (WordNode.dualWord (ws.word (ra w)) ++ ws.word (ra w)).map X.letterOf from rfl,
          leftLift_capWord hmate, List.map_append, List.take_append_of_le_length (by simp [WordNode.dualWord]; omega)]
      · rw [segTyped_spelled (hone w hwA) hspW]
        have hj0 : j < (ws0.word w).length := hn ▸ hj
        have hv := hin ((ws0.word w).length + j) (by rw [hsrcL]; omega) H lf ν
        rw [srcEnds_cap_getD ws0 (by omega : (ws0.word w).length + j < 2 * (ws0.word w).length)] at hv
        simp only [show ¬ ((ws0.word w).length + j < (ws0.word w).length) by omega, ↓reduceIte, srcMult,
          AccTerm.eval, inv_one, one_mul, Nat.add_sub_cancel_left] at hv
        have he := hend (w, j) false hwA hj0
        simp only [endPort, endDual, Bool.false_eq_true, ↓reduceIte, endLift] at he
        dsimp only
        rw [listGetD_drop, getD_segPairs _ hj, hn, hv]
        convert he using 2
        rw [show inLettersC X ws (CExpr.cap (ra w, false) : CExpr R₀.signature) =
          (WordNode.dualWord (ws.word (ra w)) ++ ws.word (ra w)).map X.letterOf from rfl, List.map_append]
        have hd : ((WordNode.dualWord (ws.word (ra w))).map X.letterOf).length = (ws.word (ra w)).length := by
          simp [WordNode.dualWord]
        rw [← hd, placeLift_append_right]
        rfl
  | .comp f g, ρ, offW, offV, ms, hnd, hT, hlenW, hlen, hsp, hone, hwc, hC, hF, hms, hin, hend => by
      obtain ⟨hTf, hTg, hfg⟩ := hT
      obtain ⟨hFf, hFg, hmid⟩ := hF
      obtain ⟨hCf, hCg⟩ := creatorsAt_comp hC
      have hndf := (List.nodup_append.mp hnd).1
      have hndg := (List.nodup_append.mp hnd).2.1
      have hlenfg : (f.tgtPos ws0).length = (g.srcPos ws0).length := by
        have := congrArg List.length hfg
        rwa [Expr.tgt_eq ws0 f, Expr.src_eq ws0 g, List.length_map, List.length_map] at this
      have hlf : ∀ a ∈ f.addresses, (segs (ra a)).length = (ws0.word a).length :=
        fun a ha => hlen a (List.mem_append_left _ ha)
      obtain ⟨hl1, h1⟩ := memOut_flow NT ws ra cutsAt segs mem cw cv ws0 val f offW offV ms hTf hlf hCf hFf hms hin
      refine ⟨sidesTypedH_of_ends hmate val ν lf f ρ offW offV ms hndf hTf
        (fun a ha => hlenW a (List.mem_append_left _ ha)) hlf (fun a ha => hsp a (List.mem_append_left _ ha))
        (fun a ha => hone a (List.mem_append_left _ ha)) hwc.1 hCf hFf hms hin (fun x b hx hx2 => ?_),
        sidesTypedH_of_ends hmate val ν lf g ρ _ _ _ hndg hTg
        (fun a ha => hlenW a (List.mem_append_right _ ha)) (fun a ha => hlen a (List.mem_append_right _ ha))
        (fun a ha => hsp a (List.mem_append_right _ ha)) (fun a ha => hone a (List.mem_append_right _ ha)) hwc.2 hCg
        hFg (hl1.trans hlenfg) (fun i hi => ?_) (fun x b hx hx2 => ?_)⟩
      · have he := hend x b (List.mem_append_left _ hx) hx2
        simpa only [endPort, endDual, endLift, hx, ↓reduceIte] using he
      · have hi' : i < (f.tgtPos ws0).length := hlenfg ▸ hi
        intro _ _ leaf fr
        rw [h1 i hi' _ leaf fr]
        have hm := hmid i hi' _ leaf fr
        simp only [AccTerm.eval] at hm ⊢
        rw [hm, ← mul_assoc, inv_mul_cancel, one_mul]
      · have hnf : x.1 ∉ f.addresses := fun hf => List.disjoint_of_nodup_append hnd hf hx
        have he := hend x b (List.mem_append_right _ hx) hx2
        simpa only [endPort, endDual, endLift, hnf, ↓reduceIte] using he
  | .tensor f g, ρ, offW, offV, ms, hnd, hT, hlenW, hlen, hsp, hone, hwc, hC, hF, hms, hin, hend => by
      obtain ⟨hTf, hTg⟩ := hT
      obtain ⟨hFf, hFg⟩ := hF
      obtain ⟨hCf, hCg⟩ := creatorsAt_tensor hC
      have hndf := (List.nodup_append.mp hnd).1
      have hndg := (List.nodup_append.mp hnd).2.1
      have hlf : ∀ a ∈ f.addresses, (segs (ra a)).length = (ws0.word a).length :=
        fun a ha => hlen a (List.mem_append_left _ ha)
      have hlg : ∀ a ∈ g.addresses, (segs (ra a)).length = (ws0.word a).length :=
        fun a ha => hlen a (List.mem_append_right _ ha)
      have hsf : (f.segSrc segs ra).length = (f.srcPos ws0).length := length_segSrc ra segs ws0 f hlf
      have hms' : ms.length = (f.srcPos ws0).length + (g.srcPos ws0).length := by
        simpa [Expr.srcPos] using hms
      set R₂ := rootTerm (recipeC NT ws ra cutsAt g) (offV + nVars (recipeC NT ws ra cutsAt f)) with hR₂
      refine ⟨sidesTypedH_of_ends hmate val ν lf f _ offW offV _ hndf hTf
        (fun a ha => hlenW a (List.mem_append_left _ ha)) hlf (fun a ha => hsp a (List.mem_append_left _ ha))
        (fun a ha => hone a (List.mem_append_left _ ha)) hwc.1 hCf hFf ?_ (fun i hi => ?_) (fun x b hx hx2 => ?_),
        sidesTypedH_of_ends hmate val ν lf g ρ _ _ _ hndg hTg
        (fun a ha => hlenW a (List.mem_append_right _ ha)) hlg
        (fun a ha => hsp a (List.mem_append_right _ ha)) (fun a ha => hone a (List.mem_append_right _ ha)) hwc.2 hCg
        hFg ?_ (fun i hi => ?_) (fun x b hx hx2 => ?_)⟩
      · simp only [armIn, List.length_map, List.length_take, hsf]
        omega
      · intro _ _ leaf fr
        have hi2 : i < (f.segSrc segs ra).length := hsf ▸ hi
        have ha : (armIn NT ws ra cutsAt segs f g offV ms).getD i .one = .mul R₂ (ms.getD i .one) := by
          unfold armIn
          rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_take_of_lt hi2,
            List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
          rfl
        have hm : srcMult NT ws ra cutsAt segs (.tensor f g) offV i =
            .mul (srcMult NT ws ra cutsAt segs f offV i) R₂ := by
          simp only [srcMult, hi2, ↓reduceIte, hR₂]
        have he : (Expr.srcEnds ws0 (.tensor f g)).getD i ((0, 0), false) =
            (Expr.srcEnds ws0 f).getD i ((0, 0), false) :=
          List.getD_append _ _ _ _ (by simpa [Expr.srcEnds] using hi)
        have h := hin i (by simp [Expr.srcPos]; omega) _ leaf fr
        rw [hm, he] at h
        rw [ha]
        simp only [AccTerm.eval, mul_inv_rev] at h ⊢
        rw [h]
        group
      · have he := hend x b (List.mem_append_left _ hx) hx2
        simpa only [endPort, endDual, endLift, hx, ↓reduceIte] using he
      · simp only [List.length_drop, hsf]
        omega
      · intro _ _ leaf fr
        have hi2 : (f.segSrc segs ra).length + i < ms.length := by omega
        rw [listGetD_drop]
        have hm : srcMult NT ws ra cutsAt segs (.tensor f g) offV ((f.segSrc segs ra).length + i) =
            srcMult NT ws ra cutsAt segs g (offV + nVars (recipeC NT ws ra cutsAt f)) i := by
          simp only [srcMult, show ¬ ((f.segSrc segs ra).length + i < (f.segSrc segs ra).length) by omega,
            ↓reduceIte, Nat.add_sub_cancel_left]
        have he : (Expr.srcEnds ws0 (.tensor f g)).getD ((f.segSrc segs ra).length + i) ((0, 0), false) =
            (Expr.srcEnds ws0 g).getD i ((0, 0), false) := by
          rw [show Expr.srcEnds ws0 (.tensor f g) = Expr.srcEnds ws0 f ++ Expr.srcEnds ws0 g from rfl, hsf,
            show (f.srcPos ws0).length = (Expr.srcEnds ws0 f).length from rfl]
          simp [List.getD_eq_getElem?_getD, List.getElem?_append_right]
        have h := hin ((f.segSrc segs ra).length + i) (by simp [Expr.srcPos]; omega) _ leaf fr
        rw [hm, he] at h
        exact h
      · have hnf : x.1 ∉ f.addresses := fun hf => List.disjoint_of_nodup_append hnd hf hx
        have he := hend x b (List.mem_append_right _ hx) hx2
        simpa only [endPort, endDual, endLift, hnf, ↓reduceIte] using he


variable {addr : ℕ → ℕ} {segsAt : ℕ → List (ℕ × Bool × Bool × ℕ)} {listOne : ℕ → Bool}
  {tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ} {Cut : ℕ × ℕ → Prop} {rail : Letter → Bool}

/-- **The sides of the atoms of an owner are typed** Lemmas 14.34, 14.35 and 14.37: read at the
leaves at `lf`, the twists of the occurrences, and the frames at `ν`, the values `vT` carried along the cut strands and
by the flow of the recipe, when the anchors of the cut strands (the target ends of the entering runs and the inner
starts) are typed by their values and the rail letters are typed at every lift. -/
theorem sidesTypedH_owner (hmate : ∀ x, T.σ (X.letterOf (dualLetter x)) = (T.σ (X.letterOf x))⁻¹)
    {r : Recipe} {row : List (ℕ × Bool)}
    (hS : OwnerWalkShape T X ws NT ra cutsAt P segs addr segsAt ws0 listOne tsrc rail r row) (hTy : r.Typed ws0)
    (ent : ℕ × Bool → List Bool) (vT : (ℕ × ℕ) × Bool → AccTerm) (ν lf : ℕ → H) (ρ : H)
    (hleaf : ∀ j < (CExpr.varKinds (recipeC NT ws ra cutsAt r)).length,
      lf j = varTwist T ((CExpr.occLifts (outPC T X ws) ρ (recipeC NT ws ra cutsAt r)).getD j none))
    (hvT : ∀ u x y, Expr.cutPartner ws0 listOne tsrc Cut r u x = some y →
      (vT y).eval lf ν = (if u then 1 else
        (joinFactor NT ws ra cutsAt segs ws0 listOne tsrc r 0 x).eval lf ν) * (vT x).eval lf ν)
    (anc : (ℕ × ℕ) × Bool → (ℕ × ℕ) × Bool) (Inner : (ℕ × ℕ) × Bool → Prop)
    (hanc : ∀ e, e.1 ∈ Expr.positions ws0 r → rail ((ws.word (ra e.1.1)).getD e.1.2 (0, false)) = false →
      Expr.CutFree ws0 listOne tsrc Cut r (anc e) ∧ Expr.CutLinked ws0 listOne tsrc Cut r (anc e) e ∧
        (anc e).1 ∈ Expr.positions ws0 r ∧
        ((∃ k i, ∃ hk : k < row.length, i < (portSegsAt segsAt addr row[k]).length ∧ RunEnt ent row k i ∧
          anc e = runEnd addr segsAt ws0 r row k i) ∨ Inner (anc e)))
    (hinner : ∀ a, Inner a → EndTyped T X ws NT ra cutsAt st tw P segs r ρ ((vT a).eval lf ν) a)
    (hent : ∀ k i (hk : k < row.length), i < (portSegsAt segsAt addr row[k]).length → RunEnt ent row k i →
      EndTyped T X ws NT ra cutsAt st tw P segs r ρ ((vT (runEnd addr segsAt ws0 r row k i)).eval lf ν)
        (runEnd addr segsAt ws0 r row k i))
    (hrail : ∀ (x : ℕ × ℕ) (b : Bool), x.1 ∈ r.addresses → x.2 < (ws0.word x.1).length →
      rail ((ws.word (ra x.1)).getD x.2 (0, false)) = true → ∀ u : H,
        TypesPort T X.letterOf st tw P (endPort ra segs r (x, b)) u)
    (hC : CreatorsAt NT ws ra cutsAt segs mem cw cv r 0 0) (hF : FlowLaws NT ws ra cutsAt segs mem ws0 vT r 0)
    (hsrc : r.srcPos ws0 = []) :
    SidesTypedH T X.letterOf st tw P X NT ws ra cutsAt segs cw cv (fun m => m.eval lf ν) ρ r 0 0 [] := by
  refine sidesTypedH_of_ends hmate vT ν lf r ρ 0 0 [] hS.nodup hTy hS.len hS.segLen hS.spellR hS.oneR hS.words hC hF
    (by simp [hsrc]) (fun i hi => by simp [hsrc] at hi) (fun x b hx hx2 => ?_)
  cases hr : rail ((ws.word (ra x.1)).getD x.2 (0, false))
  · have hpos : (x, b).1 ∈ Expr.positions ws0 r :=
      List.mem_flatMap.mpr ⟨x.1, hx, (Expr.mem_posWord ws0).mpr ⟨rfl, hx2⟩⟩
    exact endTyped_owner hmate hS ent vT (fun j hj => by rw [Nat.zero_add]; exact hleaf j hj) hvT anc Inner hanc
      hinner hent (x, b) hpos hr
  · exact hrail x b hx hx2 hr _


end Flow

end SymPlGH.Record.Direct
