module

public import SymPlGH.Paper.Section14PlusRotStartA
public import SymPlGH.Paper.Section14PlusRotNodeSimSides
public import SymPlGH.Paper.Section14PlusDiscLeavesParts
public import SymPlGH.Paper.Section14PlusInclusionAdjNatural
public import SymPlGH.Paper.Section14PlusTextDiscClose
public import SymPlGH.Paper.Section14PlusRotNoneLeaves

/-!
# A summed term vanishes at a local tensor with a code that kills it (Lemma 14.36, with Lemma 14.43)

The summed term at the unit of a compressed expression with keys is built from those of its arms by composites and
tensor products (`denC_comp_zero_left`, …). So where the valuation gives, at the key of some local tensor of the
expression, a code at which the summed term of that local tensor alone vanishes at every lift, the summed term of the
expression vanishes at every lift (`denC_zero_of_occ`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.Evaluation.Odd.Record

section Generic

variable {n : ℕ} {S : CouponSignature n} {d : ℕ} (Dt : PTData S d) (X : CompressedExpansion S) (ws : WordProgram)
  (α : PlusVarKey → Option (Fin d))

/-- **A summed term vanishes where a local tensor of it vanishes**: when at the key `key` of the local tensor `k` at
the position `m` the summed term of the local tensor alone vanishes at every lift, so does that of the expression. -/
theorem denC_zero_of_occ (Bad : Fin S.coupons → PlusVarKey → Prop)
    (hocc : ∀ k key, Bad k key → ∀ ρ (mm : DenMat Dt), Dt.denC X ws ρ (.occ k) α [key] = some mm → mm.2.2 = 0) :
    ∀ (c : CExpr S) (ks : List PlusVarKey), ks.length = plusVarCount c →
      ∀ (m : ℕ) (k : Fin S.coupons) (key : PlusVarKey), (plusVarLeaves c)[m]? = some (.occ k) → ks[m]? = some key →
        Bad k key → ∀ ρ (mm : DenMat Dt), Dt.denC X ws ρ c α ks = some mm → mm.2.2 = 0
  | .occ k', ks, hl, m, k, key, hx, hk, hb => by
      rcases m with _ | m
      · simp only [plusVarLeaves, List.getElem?_cons_zero, Option.some.injEq] at hx
        cases hx
        obtain ⟨key', rfl⟩ : ∃ key', ks = [key'] := by
          rcases ks with _ | ⟨a, _ | ⟨b, l⟩⟩
          · simp [plusVarCount] at hl
          · exact ⟨a, rfl⟩
          · simp [plusVarCount] at hl
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hk
        subst hk
        exact hocc _ key' hb
      · simp [plusVarLeaves] at hx
  | .read _, _, _, m, _, _, hx, _, _ => by
      rcases m with _ | m <;> simp [plusVarLeaves] at hx
  | .select ls, _, _, m, _, _, hx, _, _ => by
      simp only [plusVarLeaves, List.getElem?_map, Option.map_eq_some_iff] at hx
      obtain ⟨_, _, h⟩ := hx
      cases h
  | .table _ _ _, _, _, m, _, _, hx, _, _ => by simp [plusVarLeaves] at hx
  | .identity _, _, _, m, _, _, hx, _, _ => by simp [plusVarLeaves] at hx
  | .cup _, _, _, m, _, _, hx, _, _ => by simp [plusVarLeaves] at hx
  | .cap _, _, _, m, _, _, hx, _, _ => by simp [plusVarLeaves] at hx
  | .comp f g, ks, hl, m, k, key, hx, hk, hb => by
      have hlf : (ks.take (plusVarCount f)).length = plusVarCount f := by
        simp only [List.length_take, plusVarCount] at hl ⊢; omega
      have hlg : (ks.drop (plusVarCount f)).length = plusVarCount g := by
        simp only [List.length_drop, plusVarCount] at hl ⊢; omega
      have hsplit : ks = ks.take (plusVarCount f) ++ ks.drop (plusVarCount f) := (List.take_append_drop _ _).symm
      have hcf : (plusVarLeaves f).length = plusVarCount f := (plusVarCount_eq_length f).symm
      intro ρ mm hmm
      rw [hsplit] at hmm
      simp only [plusVarLeaves] at hx
      by_cases hm : m < plusVarCount f
      · rw [List.getElem?_append_left (by omega)] at hx
        have hk' : (ks.take (plusVarCount f))[m]? = some key := by rw [List.getElem?_take_of_lt hm]; exact hk
        exact denC_comp_zero_left Dt X ws ρ α hlf
          (denC_zero_of_occ Bad hocc f _ hlf m k key hx hk' hb ρ) mm hmm
      · rw [List.getElem?_append_right (by omega), hcf] at hx
        have hk' : (ks.drop (plusVarCount f))[m - plusVarCount f]? = some key := by
          rw [List.getElem?_drop, Nat.add_sub_cancel' (by omega)]; exact hk
        exact denC_comp_zero_right Dt X ws ρ α hlf
          (denC_zero_of_occ Bad hocc g _ hlg (m - plusVarCount f) k key hx hk' hb ρ) mm hmm
  | .tensor f g, ks, hl, m, k, key, hx, hk, hb => by
      have hlf : (ks.take (plusVarCount f)).length = plusVarCount f := by
        simp only [List.length_take, plusVarCount] at hl ⊢; omega
      have hlg : (ks.drop (plusVarCount f)).length = plusVarCount g := by
        simp only [List.length_drop, plusVarCount] at hl ⊢; omega
      have hsplit : ks = ks.take (plusVarCount f) ++ ks.drop (plusVarCount f) := (List.take_append_drop _ _).symm
      have hcf : (plusVarLeaves f).length = plusVarCount f := (plusVarCount_eq_length f).symm
      intro ρ mm hmm
      rw [hsplit] at hmm
      simp only [plusVarLeaves] at hx
      by_cases hm : m < plusVarCount f
      · rw [List.getElem?_append_left (by omega)] at hx
        have hk' : (ks.take (plusVarCount f))[m]? = some key := by rw [List.getElem?_take_of_lt hm]; exact hk
        exact denC_tensor_zero_left Dt X ws ρ α hlf
          (denC_zero_of_occ Bad hocc f _ hlf m k key hx hk' hb) mm hmm
      · rw [List.getElem?_append_right (by omega), hcf] at hx
        have hk' : (ks.drop (plusVarCount f))[m - plusVarCount f]? = some key := by
          rw [List.getElem?_drop, Nat.add_sub_cancel' (by omega)]; exact hk
        exact denC_tensor_zero_right Dt X ws ρ α hlf
          (denC_zero_of_occ Bad hocc g _ hlg (m - plusVarCount f) k key hx hk' hb ρ) mm hmm

theorem atUnit_zero_gen {Λ V Y 𝕜 : Type} [Fintype Λ] [DecidableEq Λ] [CommRing 𝕜] (A : RegAlgebra Λ 𝕜) :
    atUnit A (0 : Matrix (Λ × V) ((Λ × Λ) × Y) 𝕜) = 0 := by
  ext p q
  simp [atUnit]

end Generic

/-! ## The own variables of the disc of a map of a rotated form -/

section Own

open SymPlGH.Paper.Section14Composite SymPlGH.NativeOwner

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit} {r : Record}

/-- **The variables of the disc of the map of a rotated form with the seams**: a variable keyed by a key of the disc
of the map of the form, or a variable of the node whose key of a local tensor keys a local tensor of the catalogue at
a wire spelled as a dual current (`RotNoneLeaf`). -/
theorem rotDiscKeysS_own (cands : Bool → List Letter) {i tR tL j k : ℕ}
    (hi : r.exprs.getD i (.cup 0) = .rotMap tR tL j k) {dJ Δ : Disc Letter (Section14Composite.Piece P)}
    {dk : List PlusVarKey}
    (hΔ : rotMapDisc' Cat r.program (Record.discLeg Cat K r) cands K (r.exprLegs K) (some dJ) i tR tL j k = some Δ)
    (hldk : dk.length = plusVarCount (flatten Cat r.program (dJ.term (plusKinds Cat r.program)))) :
    List.Forall₂ (fun key x => key ∈ dk ∨ RotNoneLeaf Cat key x)
      (rotDiscKeysS Cat r.program (Record.discLeg Cat K r) K (r.exprLegs K) seamCtrA seamCtrI i tR tL j k dk)
      (plusVarLeaves (flatten Cat r.program (Δ.term (plusKinds Cat r.program)))) := by
  have hJ : List.Forall₂ (fun key x => key ∈ dk ∨ RotNoneLeaf Cat key x) dk
      (plusVarLeaves (flatten Cat r.program (dJ.term (plusKinds Cat r.program)))) :=
    forall₂_of_rel_getElem? _ _ (by rw [hldk, plusVarCount_eq_length]) fun m key x hk _ =>
      Or.inl (List.mem_of_getElem? hk)
  have up : ∀ {ks : List PlusVarKey} {xs : List (CExpr P.R.signature)}, List.Forall₂ (RotNoneLeaf Cat) ks xs →
      List.Forall₂ (fun key x => key ∈ dk ∨ RotNoneLeaf Cat key x) ks xs := fun h => h.imp fun {_ _} h' => Or.inr h'
  unfold rotMapDisc' at hΔ
  unfold rotDiscKeysS
  split at hΔ
  · rename_i dJ' lR lL lJ e1 e2 e3 e4
    cases e1
    rw [e2, e3, e4]
    split at hΔ
    · rename_i cJ cR cL cLt cRt f1 f2 f3 f4 f5
      simp only [f1, f2, f3, f4, f5]
      split_ifs at hΔ with hn
      split at hΔ
      · rename_i oR oL g1 g2
        obtain ⟨ss, hss, rfl⟩ := Option.map_eq_some_iff.mp hΔ
        simp only [hn, ↓reduceIte, g1, g2]
        have hRs := rotSidePieces_spec Cat _ _ g1
        have hLs := rotSidePieces_spec Cat _ _ g2
        have sR := side_rotNone hi (by decide : (0 : ℕ) < 2) (by decide : 2 ≤ 3) hRs true
          (Cat.ports r.program cJ.1).length
        have sL := side_rotNone hi (by decide : (1 : ℕ) < 2) (by decide : 2 ≤ 2) hLs false
          (Cat.ports r.program cJ.1).length
        have hlen := (seamsOf_specS 1 _ hss).1
        have hpos : 0 < (rotPorts Cat r.program cJ.1).length := by
          unfold rotPorts
          cases h : dualPorts (Cat.ports r.program cJ.1) <;> simp
        have sS := seams_rotNone hi 1 _ hss
        rw [← seamOrder_keysS] at sS
        rw [leaves_rotDiscS Cat r.program oR oL ss cJ.1 cJ.2 dJ (by omega)]
        exact List.rel_append (List.rel_append (List.rel_append (List.rel_append (List.rel_append (up sR.1)
          (up sL.1)) (up sS)) (up sL.2)) (up sR.2)) hJ
      · cases hΔ
    · cases hΔ
  · cases hΔ

/-- **No key of the node in the disc with the seams is that of a reader at the source of an inclusion**, where the
string of the rotation has a port: such a key of the disc is a key of the disc of the map of the form. -/
theorem rotDiscKeysS_some_mem (cands : Bool → List Letter) {i tR tL j k : ℕ}
    (hi : r.exprs.getD i (.cup 0) = .rotMap tR tL j k) {dJ Δ : Disc Letter (Section14Composite.Piece P)}
    {dk : List PlusVarKey}
    (hΔ : rotMapDisc' Cat r.program (Record.discLeg Cat K r) cands K (r.exprLegs K) (some dJ) i tR tL j k = some Δ)
    (hports : ∀ cJ cR cL cLt cRt, RotNodeAt K r i tR tL j k cJ cR cL cLt cRt → Cat.ports r.program cJ.1 ≠ [])
    {i' j' : ℕ} {o : ℕ × ℕ}
    (hk : PlusVarKey.rot i' j' (some o) ∈
      rotDiscKeysS Cat r.program (Record.discLeg Cat K r) K (r.exprLegs K) seamCtrA seamCtrI i tR tL j k dk) :
    PlusVarKey.rot i' j' (some o) ∈ dk := by
  unfold rotMapDisc' at hΔ
  unfold rotDiscKeysS at hk
  split at hΔ
  · rename_i dJ' lR lL lJ e1 e2 e3 e4
    cases e1
    rw [e2, e3, e4] at hk
    split at hΔ
    · rename_i cJ cR cL cLt cRt f1 f2 f3 f4 f5
      simp only [f1, f2, f3, f4, f5] at hk
      split_ifs at hΔ with hn
      split at hΔ
      · rename_i oR oL g1 g2
        simp only [hn, ↓reduceIte, g1, g2] at hk
        have hnode : RotNodeAt K r i tR tL j k cJ cR cL cLt cRt := ⟨hi, lR, lL, lJ, e2, e3, e4, f1, f2, f3, f4, f5, hn⟩
        have hp : 0 < (Cat.ports r.program cJ.1).length :=
          List.length_pos_of_ne_nil (hports cJ cR cL cLt cRt hnode)
        have incl : ∀ {ji ja : ℕ} (s : Bool) {Yf uS uT : Word} {o' : Option (RotSide P)}, ji < 2 →
            SideSpec Cat r.program (Record.discLeg Cat K r) K i ji ja Yf uS uT o' →
            PlusVarKey.rot i' j' (some o) ∉ rotSideInclKeys (Record.discLeg Cat K r) i ji s
              (Cat.ports r.program cJ.1).length o' := by
          intro ji ja s Yf uS uT o' hji hs hm
          cases o' with
          | none => simp [rotSideInclKeys] at hm
          | some sp =>
              obtain ⟨a, b, N, x, y, -, -, -, -, ha, -, -, -, -, -, rfl⟩ := hs
              simp only [rotSideInclKeys, ha] at hm
              rw [rotOccKeys_incl hi hji] at hm
              simp [rotInclKey, hp, hji] at hm
        have adj : ∀ {ji ja : ℕ} {Yf uS uT : Word} {o' : Option (RotSide P)}, 2 ≤ ja →
            SideSpec Cat r.program (Record.discLeg Cat K r) K i ji ja Yf uS uT o' →
            PlusVarKey.rot i' j' (some o) ∉ rotSideAdjKeys (Record.discLeg Cat K r) i ja o' := by
          intro ji ja Yf uS uT o' hja hs hm
          cases o' with
          | none => simp [rotSideAdjKeys] at hm
          | some sp =>
              obtain ⟨a, b, N, x, y, -, -, -, -, ha, -, -, -, -, -, rfl⟩ := hs
              simp only [rotSideAdjKeys] at hm
              rw [rotOccKeys_adj hi hja] at hm
              simp at hm
        have seam : PlusVarKey.rot i' j' (some o) ∉ (seamOrder (rotPorts Cat r.program cJ.1).length oR.isSome
            oL.isSome).flatMap (fun sm => seamKeys i sm.1 sm.2 (seamCtrA sm.1 sm.2) (seamCtrI sm.1 sm.2)) := by
          intro hm
          obtain ⟨sm, -, hsm⟩ := List.mem_flatMap.mp hm
          simp [seamKeys] at hsm
        have hRs := rotSidePieces_spec Cat _ _ g1
        have hLs := rotSidePieces_spec Cat _ _ g2
        simp only [List.mem_append] at hk
        rcases hk with ((((h | h) | h) | h) | h) | h
        · exact absurd h (incl true (by decide) hRs)
        · exact absurd h (incl false (by decide) hLs)
        · exact absurd h seam
        · exact absurd h (adj (by decide) hLs)
        · exact absurd h (adj (by decide) hRs)
        · exact h
      · simp at hΔ
    · simp at hΔ
  · simp at hΔ

end Own

/-! ## The inclusions at a code other than the list `1` -/

section Kit

open SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record
  SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner SymPlGH.Decision.Even.Exist
  SymPlGH.Paper.Section14RecordKit SymPlGH.Paper.Section14Composite

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  (B : KitBlocks X) (V : KitBanks B)

/-- **A wire spelled as a dual current with an inclusion or its adjoint at the kit is a bank wire in its own
orientation.** -/
theorem bankWireOwn_kit {s : Bool} {N : ℕ} {c : Letter} (hw : (plusCatalogue X B V).wl c = [(N, true)])
    (hi : ((plusCatalogue X B V).inclusion s c).isSome ∨ ((plusCatalogue X B V).inclusionAdj s c).isSome) :
    c = (c.1, false) ∧ c.1 ∈ V.banks s := by
  have hb : c.1 ∈ V.banks s := by
    by_contra hb
    have h1 : (plusCatalogue X B V).inclusion s c = none := by
      show (if c.1 ∈ V.banks s then _ else none) = none
      simp only [hb, ↓reduceIte]
    have h2 : (plusCatalogue X B V).inclusionAdj s c = none := by
      show (if c.1 ∈ V.banks s then _ else none) = none
      simp only [hb, ↓reduceIte]
    rw [h1, h2] at hi
    simp at hi
  refine ⟨?_, hb⟩
  obtain ⟨a, o⟩ := c
  cases o with
  | false => rfl
  | true =>
      exfalso
      have hw' : flatLetter B.wl (a, true) = [(N, true)] := hw
      simp only [flatLetter, ↓reduceIte, V.bankWord s a hb] at hw'
      simp [WordNode.dualWord] at hw'

/-- **A moved code is the list `1` only if the code is.** -/
theorem plusOccMove_eq_one (l : Equiv.Perm (ClassVariant D DL DR C))
    (x : Fin (textLabelCount (plusTDatum X (routeTyping X) (kitExtra X B V))))
    (h : (plusPTData X (routeTyping X) (kitExtra X B V)).occMove l x =
      textLabelCode (plusTDatum X (routeTyping X) (kitExtra X B V)) 1) :
    x = textLabelCode (plusTDatum X (routeTyping X) (kitExtra X B V)) 1 := by
  by_cases hx : ∃ g, textLabelCode (plusTDatum X (routeTyping X) (kitExtra X B V)) g = x
  · obtain ⟨g, rfl⟩ := hx
    have hm : (plusPTData X (routeTyping X) (kitExtra X B V)).occMove l
        (textLabelCode (plusTDatum X (routeTyping X) (kitExtra X B V)) g) =
          textLabelCode (plusTDatum X (routeTyping X) (kitExtra X B V))
            (plusAct X (routeTyping X) (kitExtra X B V) l g) := by
      have hx' : ∃ g', textLabelCode (plusTDatum X (routeTyping X) (kitExtra X B V)) g' =
          textLabelCode (plusTDatum X (routeTyping X) (kitExtra X B V)) g := ⟨g, rfl⟩
      show (if h : ∃ g', textLabelCode (plusTDatum X (routeTyping X) (kitExtra X B V)) g' =
          textLabelCode (plusTDatum X (routeTyping X) (kitExtra X B V)) g then
          textLabelCode (plusTDatum X (routeTyping X) (kitExtra X B V))
            (plusAct X (routeTyping X) (kitExtra X B V) l (Classical.choose h))
        else textLabelCode (plusTDatum X (routeTyping X) (kitExtra X B V)) g) = _
      rw [dif_pos hx', (textLabelCode _).injective (Classical.choose_spec hx')]
    rw [hm] at h
    have h1 := (textLabelCode _).injective h
    have hinj := RecordDatum.act_injective (plusTD_laws X (routeTyping X) (kitExtra X B V))
      (plusTwist_laws X (routeTyping X) (kitExtra X B V)) l
    have h2 : plusAct X (routeTyping X) (kitExtra X B V) l g = plusAct X (routeTyping X) (kitExtra X B V) l 1 := by
      rw [h1, act_one_of_slotTwist (plusSlotTwist X (routeTyping X) (kitExtra X B V)) l]
    rw [hinj h2]
  · have hm : (plusPTData X (routeTyping X) (kitExtra X B V)).occMove l x = x := by
      show (if h : ∃ g, textLabelCode (plusTDatum X (routeTyping X) (kitExtra X B V)) g = x then _ else x) = x
      rw [dif_neg hx]
    rw [hm] at h
    exact h

set_option maxHeartbeats 4000000 in
/-- **The summed term of an inclusion or of the adjoint of an inclusion of a bank wire vanishes at every code other
than the list `1`**, at every lift. -/
theorem plusOcc_denC_zero (ws : WordProgram) (s : Bool) (b : ℕ)
    {k : Fin (plusRD X (routeTyping X) (kitExtra X B V)).signature.coupons}
    (hk : (plusCatalogue X B V).inclusion s (b, false) = some k ∨
      ((plusCatalogue X B V).inclusion s (b, false)).isSome ∧ (plusCatalogue X B V).inclusionAdj s (b, false) = some k)
    (α : PlusVarKey → Option (Fin (textLabelCount (plusTDatum X (routeTyping X) (kitExtra X B V)))))
    {key : PlusVarKey} {x : Fin (textLabelCount (plusTDatum X (routeTyping X) (kitExtra X B V)))}
    (hx : α key = some x) (hx1 : x ≠ textLabelCode (plusTDatum X (routeTyping X) (kitExtra X B V)) 1) :
    ∀ ρ (mm : DenMat (plusPTData X (routeTyping X) (kitExtra X B V))),
      (plusPTData X (routeTyping X) (kitExtra X B V)).denC (plusX X (routeTyping X) (kitExtra X B V)) ws ρ (.occ k) α
        [key] = some mm → mm.2.2 = 0 := by
  intro ρ mm h
  have he : CExpr.expandVars (plusX X (routeTyping X) (kitExtra X B V)) ws (.occ k) =
      some (⟨_, _, Expr.coupon k⟩, [0]) := rfl
  rw [denC_of_expand _ _ _ he, Option.some.injEq] at h
  subst h
  have hc0 : (plusPTData X (routeTyping X) (kitExtra X B V)).keyCodesL ρ (Expr.coupon k) α [key] [0] 0 =
      some ((plusPTData X (routeTyping X) (kitExtra X B V)).occMove
        (@coordLift _ _ _ (plusPTData X (routeTyping X) (kitExtra X B V)).grp
          (plusPTData X (routeTyping X) (kitExtra X B V)).σ ρ _ _ (Expr.coupon k) 0) x) := by
    have hex : ∃ m : ℕ, ([0] : List ℕ)[m]? = some 0 := ⟨0, rfl⟩
    have hm0 : Classical.choose hex = 0 := by
      have := Classical.choose_spec hex
      rcases h : Classical.choose hex with _ | m
      · rfl
      · rw [h] at this; simp at this
    unfold PTData.keyCodesL
    rw [dif_pos hex, hm0]
    simp only [List.getElem?_cons_zero, Option.bind_some, hx, Option.map_some]
    rfl
  have hcj : ∀ j, 0 < j → (plusPTData X (routeTyping X) (kitExtra X B V)).keyCodesL ρ (Expr.coupon k) α [key] [0] j =
      none := by
    intro j hj
    have hex : ¬ ∃ m : ℕ, ([0] : List ℕ)[m]? = some j := by
      rintro ⟨m, hm⟩
      rcases m with _ | m
      · simp at hm; omega
      · simp at hm
    unfold PTData.keyCodesL
    rw [dif_neg hex]
  generalize (plusPTData X (routeTyping X) (kitExtra X B V)).keyCodesL ρ (Expr.coupon k) α [key] [0] = c at hc0 hcj ⊢
  generalize hyd : (plusPTData X (routeTyping X) (kitExtra X B V)).occMove
      (@coordLift _ _ _ (plusPTData X (routeTyping X) (kitExtra X B V)).grp
        (plusPTData X (routeTyping X) (kitExtra X B V)).σ ρ _ _ (Expr.coupon k) 0) x = y at hc0
  have hy1 : y ≠ textLabelCode (plusTDatum X (routeTyping X) (kitExtra X B V)) 1 :=
    fun h1 => hx1 (plusOccMove_eq_one X B V _ x (hyd.trans h1))
  show (plusPTData X (routeTyping X) (kitExtra X B V)).den ρ (Expr.coupon k) c = 0
  unfold PTData.den partDen
  letI : Group (plusPTData X (routeTyping X) (kitExtra X B V)).H := (plusPTData X (routeTyping X) (kitExtra X B V)).grp
  by_cases hg : ∃ g, textLabelCode (plusTDatum X (routeTyping X) (kitExtra X B V)) g = y
  · obtain ⟨g, hgy⟩ := hg
    have hg1 : g ≠ 1 := fun h1 => hy1 (by rw [← hgy, h1])
    have key := partTerm_coupon (plusPTData X (routeTyping X) (kitExtra X B V)).code (plusPTData X (routeTyping X) (kitExtra X B V)).hr ((plusPTData X (routeTyping X) (kitExtra X B V)).R.regAlgebra (plusPTData X (routeTyping X) (kitExtra X B V)).laws) (plusPTData X (routeTyping X) (kitExtra X B V)).dim (plusPTData X (routeTyping X) (kitExtra X B V)).σ (plusPTData X (routeTyping X) (kitExtra X B V)).P (plusPTData X (routeTyping X) (kitExtra X B V)).mat
      (fun t g => (plusPTData X (routeTyping X) (kitExtra X B V)).R.conjResolution ((plusPTData X (routeTyping X) (kitExtra X B V)).B t) g) (plusPTData X (routeTyping X) (kitExtra X B V)).Θ ρ k c g (by rw [hc0, ← hgy]; rfl) hcj
    erw [key]
    rcases hk with hk | ⟨hk₀, hk⟩
    · erw [plusInclusion_liftTerm_eq_zero X B V s b hk _ _ ρ g hg1]
      exact atUnit_zero_gen _
    · obtain ⟨k₀, hk₀⟩ := Option.isSome_iff_exists.mp hk₀
      erw [plusInclusionAdj_liftTerm_eq_zero X B V s b hk₀ hk _ _ ρ g hg1]
      exact atUnit_zero_gen _
  · have hz : partTerm (plusPTData X (routeTyping X) (kitExtra X B V)).code (plusPTData X (routeTyping X) (kitExtra X B V)).hr ((plusPTData X (routeTyping X) (kitExtra X B V)).R.regAlgebra (plusPTData X (routeTyping X) (kitExtra X B V)).laws) (plusPTData X (routeTyping X) (kitExtra X B V)).dim (plusPTData X (routeTyping X) (kitExtra X B V)).σ (plusPTData X (routeTyping X) (kitExtra X B V)).P (plusPTData X (routeTyping X) (kitExtra X B V)).mat
        (fun t g => (plusPTData X (routeTyping X) (kitExtra X B V)).R.conjResolution ((plusPTData X (routeTyping X) (kitExtra X B V)).B t) g) (plusPTData X (routeTyping X) (kitExtra X B V)).Θ ρ (Expr.coupon k) c = 0 := by
      unfold partTerm
      refine Finset.sum_eq_zero fun ℓ _ => ?_
      split
      · rename_i ha
        exfalso
        have h0 := ha 0 y hc0
        simp only [Expr.encode, List.getElem?_cons_zero, Option.some.injEq] at h0
        exact hg ⟨_, h0⟩
      · rfl
    rw [hz]
    exact atUnit_zero_gen _

set_option maxHeartbeats 4000000 in
/-- **The valuations `RotStartA` extend from the keys of the disc of the map of a rotated form to the keys of its disc
with the seams, wherever the summed term of the disc does not vanish** (the input `hA` of `nodeSimStepCI'_rotMap_of`),
at the kit, where the string of the rotation has a port: a code other than the list `1` at an inclusion or an adjoint of
an inclusion kills the summed term (`plusOcc_denC_zero`, `denC_zero_of_occ`), and no key of the node is that of a
reader at the source of an inclusion (`rotDiscKeysS_some_mem`). -/
theorem rotStartA_hA (K : RecordKit) (r : Record) (cands : Bool → List Letter) {i tR tL j k : ℕ}
    (hi : r.exprs.getD i (.cup 0) = .rotMap tR tL j k)
    (hports : ∀ cJ cR cL cLt cRt, RotNodeAt K r i tR tL j k cJ cR cL cLt cRt →
      (plusCatalogue X B V).ports r.program cJ.1 ≠ []) :
    ∀ (dJ Δ' : Disc Letter (Section14Composite.Piece (plusDataKit X B V))) (dk : List PlusVarKey)
      (α : PlusVarKey → Option (Fin (textLabelCount (plusTDatum X (routeTyping X) (kitExtra X B V))))),
      rotMapDisc' (plusCatalogue X B V) r.program (Record.discLeg (plusCatalogue X B V) K r) cands K (r.exprLegs K)
        (some dJ) i tR tL j k = some Δ' →
      dk.length = plusVarCount (flatten (plusCatalogue X B V) r.program (dJ.term (plusKinds (plusCatalogue X B V)
        r.program))) →
      (∃ (ρ : (plusPTData X (routeTyping X) (kitExtra X B V)).H)
          (m : DenMat (plusPTData X (routeTyping X) (kitExtra X B V))),
        (plusPTData X (routeTyping X) (kitExtra X B V)).denC (plusDataKit X B V).X
            ((plusCatalogue X B V).plusProgram r.program) ρ
            (flatten (plusCatalogue X B V) r.program (Δ'.term (plusKinds (plusCatalogue X B V) r.program))) α
            (rotDiscKeysS (plusCatalogue X B V) r.program (Record.discLeg (plusCatalogue X B V) K r) K (r.exprLegs K)
              seamCtrA seamCtrI i tR tL j k dk) = some m ∧ m.2.2 ≠ 0) →
      (∃ α'' ∈ RotStartA (textLabelCode (plusTDatum X (routeTyping X) (kitExtra X B V)) 1),
        ∀ key ∈ dk, α'' key = α key) →
      ∃ α' ∈ RotStartA (textLabelCode (plusTDatum X (routeTyping X) (kitExtra X B V)) 1),
        ∀ key ∈ rotDiscKeysS (plusCatalogue X B V) r.program (Record.discLeg (plusCatalogue X B V) K r) K
          (r.exprLegs K) seamCtrA seamCtrI i tR tL j k dk, α' key = α key := by
  classical
  intro dJ Δ' dk α hΔ hldk ⟨ρ, m, hm, hm0⟩ ⟨α'', hα'', hag⟩
  have hown := rotDiscKeysS_own (Cat := plusCatalogue X B V) cands hi hΔ hldk
  refine ⟨fun key => if key ∈ rotDiscKeysS (plusCatalogue X B V) r.program (Record.discLeg (plusCatalogue X B V) K r)
      K (r.exprLegs K) seamCtrA seamCtrI i tR tL j k dk ∧ key ∉ dk then α key else α'' key, fun key => ?_,
      fun key hk => ?_⟩
  · by_cases hc : key ∈ rotDiscKeysS (plusCatalogue X B V) r.program (Record.discLeg (plusCatalogue X B V) K r) K
        (r.exprLegs K) seamCtrA seamCtrI i tR tL j k dk ∧ key ∉ dk
    · simp only [hc, not_false_eq_true, and_self, ↓reduceIte]
      cases key with
      | rot i' j' o =>
          cases o with
          | none =>
              rcases hα : α (.rot i' j' none) with _ | x
              · simp [rotStartBox]
              · by_cases hx1 : x = textLabelCode (plusTDatum X (routeTyping X) (kitExtra X B V)) 1
                · simp [rotStartBox, hx1]
                exfalso
                obtain ⟨mi, hmi, hmk⟩ := List.getElem_of_mem hc.1
                have hlen := hown.length_eq
                have hy : ∃ y, (plusVarLeaves (flatten (plusCatalogue X B V) r.program
                    (Δ'.term (plusKinds (plusCatalogue X B V) r.program))))[mi]? = some y :=
                  ⟨_, List.getElem?_eq_getElem (by omega)⟩
                obtain ⟨y, hy⟩ := hy
                have hk' : (rotDiscKeysS (plusCatalogue X B V) r.program (Record.discLeg (plusCatalogue X B V) K r) K
                    (r.exprLegs K) seamCtrA seamCtrI i tR tL j k dk)[mi]? = some (.rot i' j' none) := by
                  rw [List.getElem?_eq_getElem hmi, hmk]
                rcases forall₂_rel_getElem? hown mi _ y hk' hy with hd | hr
                · exact hc.2 hd
                obtain ⟨k', rfl, hk'c⟩ := hr i' j' rfl
                refine hm0 (denC_zero_of_occ (plusPTData X (routeTyping X) (kitExtra X B V)) (plusDataKit X B V).X
                  ((plusCatalogue X B V).plusProgram r.program) α
                  (fun k₁ key₁ => RotNoneCoupon (plusCatalogue X B V) k₁ ∧ ∃ x₁, α key₁ = some x₁ ∧
                    x₁ ≠ textLabelCode (plusTDatum X (routeTyping X) (kitExtra X B V)) 1)
                  (fun k₁ key₁ ⟨⟨s, c, N, hw, hic⟩, x₁, hx₁, hne₁⟩ => ?_) _ _
                  (by rw [hlen]; exact (plusVarCount_eq_length (S := (plusDataKit X B V).R.signature) _).symm) mi k' _ hy hk' ⟨hk'c, x, hα, hx1⟩ ρ m hm)
                obtain ⟨hcc, hb⟩ := bankWireOwn_kit X B V hw (hic.imp (fun h => by rw [h]; rfl) (fun h => by rw [h]; rfl))
                rw [hcc] at hic
                rcases hic with hic | hic
                · exact plusOcc_denC_zero X B V _ s c.1 (Or.inl hic) α hx₁ hne₁
                · exact plusOcc_denC_zero X B V _ s c.1
                    (Or.inr ⟨plusCatalogue_inclusion_isSome X B V s hb, hic⟩) α hx₁ hne₁
          | some o' =>
              exact absurd (rotDiscKeysS_some_mem (Cat := plusCatalogue X B V) cands hi hΔ hports hc.1) hc.2
      | _ => trivial
    · simp only [hc, ↓reduceIte]
      exact hα'' key
  · by_cases hd : key ∈ dk
    · simp only [hd, not_true_eq_false, and_false, ↓reduceIte]
      exact hag key hd
    · simp only [hk, hd, not_false_eq_true, and_self, ↓reduceIte]

end Kit

end SymPlGH.Paper.Section14Record
