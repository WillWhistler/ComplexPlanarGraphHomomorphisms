module

public import SymPlGH.Paper.Section14PlusLiftWraps
public import SymPlGH.Paper.Section14PlusLiftShift
public import SymPlGH.Paper.Section14PlusRootSimRotate
public import SymPlGH.Paper.Section14PlusRotSeamDLeaves

/-!
# The keyed local tensors of the map of a rotated form (proof of Lemma 14.36, with Lemma 14.43)

In the expansion the map `φ` of a rotated form sits left of the identity of the string `Y` of the ports of its first
items, after the sides (which carry no keyed local tensor of the disc). In the disc of the node it sits inside the
inclusions and their adjoints (local tensors in their ports, whose keys are keys of no variable of the expansion) and
inside the wraps by the ports of `Y^∨`, each wrap putting the dual of the string of its port to its right; together the
wraps put `Y` to its right. So the keyed local tensors of `φ` sit at the same lifts in both (`rotMap_rel`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Composite SymPlGH.Evaluation.Odd.Record

attribute [local instance] Classical.propDecidable

variable {P : PlusData} {Cat : PlusCatalogue P} {ws0 : WordProgram} {X : CompressedExpansion P.R.signature}
  {H : Type} [Group H] {σ : Fin P.R.letters → H} {F : PlusVarKey → Prop}
  {Nt : Fin P.R.signature.coupons → Prop}

set_option quotPrecheck false
set_option hygiene false

/-- The program of the expansion. -/
local notation "𝐖" => Cat.plusProgram ws0
/-- The kinds of the parts. -/
local notation "𝐊" => plusKinds Cat ws0

theorem CtxShift.congr_g {y y' : CExpr P.R.signature} {pre : ℕ} {g g' : H} (e : g = g')
    (h : CtxShift X 𝐖 σ y y' pre g) : CtxShift X 𝐖 σ y y' pre g' := e ▸ h

/-! ## The layers of the disc -/

/-- **A local tensor in its port before a disc** puts its variables in front and keeps the contexts. -/
theorem ctxShift_localSome (q : Word) (l : Term Letter (Section14Composite.Piece P))
    (Δ : Disc Letter (Section14Composite.Piece P)) :
    CtxShift X 𝐖 σ (flatten Cat ws0 (Disc.term 𝐊 Δ))
      (flatten Cat ws0 (Disc.term 𝐊 (.local q (some l) (.disc Δ .nil)))) (plusVarCount (flatten Cat ws0 l) + 0) 1 := by
  show CtxShift X 𝐖 σ _ (.comp (flatten Cat ws0 l) (.tensor (flatten Cat ws0 (Disc.term 𝐊 Δ))
    (Cat.idPorts ws0 (Section14Composite.leafPorts Cat ws0 [])))) _ _
  refine ((CtxShift.tensor_right (pvc_idPorts _) _).trans (CtxShift.comp_left _ _)).congr_g ?_
  rw [show Section14Composite.leafPorts Cat ws0 [] = [] from rfl, ctgt_idPorts_nil]
  simp [wordPerm]

/-- A layer that is the disc itself or a local tensor in its port before it. -/
theorem ctxShift_layer {f : Disc Letter (Section14Composite.Piece P) → Disc Letter (Section14Composite.Piece P)}
    (hf : ∀ Δ, f Δ = Δ ∨ ∃ q l, f Δ = .local q (some l) (.disc Δ .nil)) (Δ : Disc Letter (Section14Composite.Piece P)) :
    ∃ pre, CtxShift X 𝐖 σ (flatten Cat ws0 (Disc.term 𝐊 Δ)) (flatten Cat ws0 (Disc.term 𝐊 (f Δ))) pre 1 := by
  rcases hf Δ with h | ⟨q, l, h⟩
  · exact ⟨0, by rw [h]; exact CtxShift.refl _⟩
  · exact ⟨_, by rw [h]; exact ctxShift_localSome q l Δ⟩

theorem inclR_layer (oR oL : Option (RotSide P)) (Δ : Disc Letter (Section14Composite.Piece P)) :
    inclR oR oL Δ = Δ ∨ ∃ q l, inclR oR oL Δ = .local q (some l) (.disc Δ .nil) := by
  cases oR <;> simp [inclR]

theorem inclL_layer (oR oL : Option (RotSide P)) (Δ : Disc Letter (Section14Composite.Piece P)) :
    inclL Cat oR oL Δ = Δ ∨ ∃ q l, inclL Cat oR oL Δ = .local q (some l) (.disc Δ .nil) := by
  cases oL <;> simp [inclL]

theorem adjL_layer (oR oL : Option (RotSide P)) (Δ : Disc Letter (Section14Composite.Piece P)) :
    adjL Cat oR oL Δ = Δ ∨ ∃ q l, adjL Cat oR oL Δ = .local q (some l) (.disc Δ .nil) := by
  cases oL <;> simp [adjL]

theorem adjR_layer (oR oL : Option (RotSide P)) (Δ : Disc Letter (Section14Composite.Piece P)) :
    adjR Cat oR oL Δ = Δ ∨ ∃ q l, adjR Cat oR oL Δ = .local q (some l) (.disc Δ .nil) := by
  cases oR <;> simp [adjR]

theorem seamAdjR_layer (oL sR : Option (RotSide P)) (Δ : Disc Letter (Section14Composite.Piece P)) :
    seamAdjR Cat oL sR Δ = Δ ∨ ∃ q l, seamAdjR Cat oL sR Δ = .local q (some l) (.disc Δ .nil) := by
  cases sR <;> simp [seamAdjR]

theorem seamInclR_layer (oL sR : Option (RotSide P)) (Δ : Disc Letter (Section14Composite.Piece P)) :
    seamInclR Cat oL sR Δ = Δ ∨ ∃ q l, seamInclR Cat oL sR Δ = .local q (some l) (.disc Δ .nil) := by
  cases sR <;> simp [seamInclR]

theorem ctxShift_seamDisc (oR oL : Option (RotSide P)) (x : Option (RotSide P) × Option (RotSide P))
    (Δ : Disc Letter (Section14Composite.Piece P)) :
    ∃ pre, CtxShift X 𝐖 σ (flatten Cat ws0 (Disc.term 𝐊 Δ)) (flatten Cat ws0 (Disc.term 𝐊 (seamDisc Cat oR oL x Δ)))
      pre 1 := by
  obtain ⟨p₁, h₁⟩ := ctxShift_layer (X := X) (σ := σ) (ws0 := ws0) (seamInclR_layer oL x.1) Δ
  obtain ⟨p₂, h₂⟩ := ctxShift_layer (X := X) (σ := σ) (ws0 := ws0) (seamAdjR_layer oL x.1) (seamInclR Cat oL x.1 Δ)
  obtain ⟨p₃, h₃⟩ := ctxShift_layer (X := X) (σ := σ) (ws0 := ws0) (inclL_layer oR x.2)
    (seamAdjR Cat oL x.1 (seamInclR Cat oL x.1 Δ))
  obtain ⟨p₄, h₄⟩ := ctxShift_layer (X := X) (σ := σ) (ws0 := ws0) (adjL_layer oR x.2)
    (inclL Cat oR x.2 (seamAdjR Cat oL x.1 (seamInclR Cat oL x.1 Δ)))
  exact ⟨_, (((h₁.trans h₂).trans h₃).trans h₄).congr_g (by simp)⟩

/-- **A wrap by a port** moves the contexts of the disc inside by the dual of the string of the port. -/
theorem ctxShift_rotWrap (hpws : ∀ ps, Cat.Listed (Cat.pws ws0 ps)) (oR oL : Option (RotSide P)) (q : ℕ × Bool)
    (Δ : Disc Letter (Section14Composite.Piece P)) :
    ∃ pre, CtxShift X 𝐖 σ (flatten Cat ws0 (Disc.term 𝐊 Δ)) (flatten Cat ws0 (Disc.term 𝐊 (rotWrap Cat ws0 oR oL q Δ)))
      pre (wordPerm σ ((WordNode.dualWord (Cat.pws ws0 [q])).map X.letterOf)) := by
  have hL : Cat.Listed (WordNode.dualWord (Cat.pws ws0 [q])) := by
    have := hpws (dualPorts [q]); rwa [pws_dualPorts_eq] at this
  have hchi : plusVarCount (flatten Cat ws0 (rotChi Cat ws0 oR oL q)) = 0 := by
    rw [plusVarCount_eq_length, leaves_rotChi]; rfl
  simp only [rotWrap, Disc.term, flatten]
  refine ⟨_, ((((CtxShift.tensor_right (pvc_idPorts _) _).trans (CtxShift.tensor_left _ _)).trans
    (CtxShift.comp_left _ _)).trans (CtxShift.comp_left _ _)).congr_g ?_⟩
  rw [dualStr_eq, ctgt_idPorts_leafPorts hL]
  group

/-- **The wraps by a list of ports with the seams between them** move the contexts of the disc inside by the dual of
the string of the ports. -/
theorem ctxShift_rotWraps' (hpws : ∀ ps, Cat.Listed (Cat.pws ws0 ps)) (oR oL : Option (RotSide P))
    (Δ : Disc Letter (Section14Composite.Piece P)) :
    ∀ (ss : List (Option (RotSide P) × Option (RotSide P))) (D : List (ℕ × Bool)),
      ∃ pre, CtxShift X 𝐖 σ (flatten Cat ws0 (Disc.term 𝐊 Δ))
        (flatten Cat ws0 (Disc.term 𝐊 (rotWraps' Cat ws0 oR oL ss D Δ))) pre
        (wordPerm σ ((WordNode.dualWord (Cat.pws ws0 D)).map X.letterOf))
  | _, [] => ⟨0, (CtxShift.refl _).congr_g (by simp [PlusCatalogue.pws, WordNode.dualWord])⟩
  | ss, [q] => by
      simp only [rotWraps']
      exact ctxShift_rotWrap hpws oR oL q Δ
  | ss, q :: q' :: rest => by
      obtain ⟨p₁, h₁⟩ := ctxShift_rotWraps' hpws oR oL Δ ss.tail (q' :: rest)
      obtain ⟨p₂, h₂⟩ := ctxShift_seamDisc (X := X) (σ := σ) (ws0 := ws0) oR oL (ss.headD (none, none))
        (rotWraps' Cat ws0 oR oL ss.tail (q' :: rest) Δ)
      obtain ⟨p₃, h₃⟩ := ctxShift_rotWrap (X := X) (σ := σ) hpws oR oL q
        (seamDisc Cat oR oL (ss.headD (none, none)) (rotWraps' Cat ws0 oR oL ss.tail (q' :: rest) Δ))
      refine ⟨_, ((h₁.trans h₂).trans h₃).congr_g ?_⟩
      have e : Cat.pws ws0 (q :: q' :: rest) = Cat.pws ws0 [q] ++ Cat.pws ws0 (q' :: rest) := by
        simp [PlusCatalogue.pws]
      rw [e, show WordNode.dualWord (Cat.pws ws0 [q] ++ Cat.pws ws0 (q' :: rest)) =
        WordNode.dualWord (Cat.pws ws0 (q' :: rest)) ++ WordNode.dualWord (Cat.pws ws0 [q]) by
          simp [WordNode.dualWord, List.map_append, List.reverse_append], List.map_append, wordPerm_append]
      group

/-- **The disc of the map of a rotated form with the seams** puts the local tensors of the sides and of the seams in
front of the variables of the disc of the map, and moves their contexts by the string `Y` of the ports of its first
items. -/
theorem ctxShift_rotDisc' (hpws : ∀ ps, Cat.Listed (Cat.pws ws0 ps)) (oR oL : Option (RotSide P))
    (ss : List (Option (RotSide P) × Option (RotSide P))) (c₁ c₂ : List Item)
    (dJ : Disc Letter (Section14Composite.Piece P)) :
    ∃ pre, CtxShift X 𝐖 σ (flatten Cat ws0 (Disc.term 𝐊 dJ))
      (flatten Cat ws0 (Disc.term 𝐊 (rotDisc' Cat ws0 oR oL ss c₁ c₂ dJ))) pre
      (wordPerm σ ((Cat.pws ws0 (Cat.ports ws0 c₁)).map X.letterOf)) := by
  obtain ⟨p₁, h₁⟩ := ctxShift_layer (X := X) (σ := σ) (ws0 := ws0) (adjR_layer oR oL) dJ
  obtain ⟨p₂, h₂⟩ := ctxShift_layer (X := X) (σ := σ) (ws0 := ws0) (adjL_layer oR oL) (adjR Cat oR oL dJ)
  obtain ⟨p₃, h₃⟩ := ctxShift_rotWraps' (X := X) (σ := σ) hpws oR oL (adjL Cat oR oL (adjR Cat oR oL dJ)) ss
    (rotPorts Cat ws0 c₁)
  obtain ⟨p₄, h₄⟩ := ctxShift_layer (X := X) (σ := σ) (ws0 := ws0) (inclL_layer oR oL)
    (rotWraps' Cat ws0 oR oL ss (rotPorts Cat ws0 c₁) (adjL Cat oR oL (adjR Cat oR oL dJ)))
  obtain ⟨p₅, h₅⟩ := ctxShift_layer (X := X) (σ := σ) (ws0 := ws0) (inclR_layer oR oL)
    (inclL Cat oR oL (rotWraps' Cat ws0 oR oL ss (rotPorts Cat ws0 c₁) (adjL Cat oR oL (adjR Cat oR oL dJ))))
  have h₆ := CtxShift.comp_right (X := X) (ws := 𝐖) (σ := σ)
    (z := flatten Cat ws0 (.tensor (.ident []) (.tensor (.atom ⟨.pairing, Cat.capPorts ws0
      (Section14Composite.leafPorts Cat ws0 (Cat.pws ws0 (Cat.ports ws0 c₁))),
      WordNode.dualWord (Cat.pws ws0 (Cat.ports ws0 c₁)) ++ Cat.pws ws0 (Cat.ports ws0 c₁), []⟩)
      (.ident (Cat.pws ws0 (Cat.ports ws0 c₂) ++ Cat.pws ws0 (Cat.ports ws0 c₁))))))
    (by simp [flatten, plusVarCount, pvc_idPorts, pvc_capPorts])
    (flatten Cat ws0 (Disc.term 𝐊 (inclR oR oL (inclL Cat oR oL (rotWraps' Cat ws0 oR oL ss (rotPorts Cat ws0 c₁)
      (adjL Cat oR oL (adjR Cat oR oL dJ)))))))
  refine ⟨_, (((((h₁.trans h₂).trans h₃).trans h₄).trans h₅).trans h₆).congr_g ?_⟩
  have e : WordNode.dualWord (Cat.pws ws0 (rotPorts Cat ws0 c₁)) = Cat.pws ws0 (Cat.ports ws0 c₁) := by
    unfold rotPorts
    split
    · rename_i hnil
      have : Cat.ports ws0 c₁ = [] := by
        have := congrArg List.length hnil
        simpa [dualPorts] using this
      rw [this]
      simp [PlusCatalogue.pws, portWordAt_emptyAddr, WordNode.dualWord]
    · rw [pws_dualPorts_eq, dualWord_dualWord]
  rw [e]
  group

/-! ## The keys of the local tensors of the sides and of the seams -/

/-- **A key of a local tensor or a leg of the map of a rotated form at the node `i`, or of a reader after a port
there.** -/
def PlusVarKey.RotOrTrans (i : ℕ) : PlusVarKey → Prop
  | .rot i' _ _ => i' = i
  | .trans i' _ _ => i' = i
  | _ => False

theorem rotLegKeysAt_rotAt (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature) (i j : ℕ) :
    ∀ (off : ℕ) (w : Word), ∀ key ∈ rotLegKeysAt leg i j off w, key.RotOrTrans i
  | _, [] => by simp [rotLegKeysAt]
  | off, a :: w => by
      intro key hk
      simp only [rotLegKeysAt, List.mem_append, List.mem_map] at hk
      rcases hk with ⟨t, -, rfl⟩ | hk
      · rfl
      · exact rotLegKeysAt_rotAt leg i j (off + 1) w key hk

theorem rotOccKeys_rotAt (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature) (i j : ℕ) (u v : Word) :
    ∀ key ∈ rotOccKeys leg i j u v, key.RotOrTrans i := by
  intro key hk
  simp only [rotOccKeys, List.mem_append, List.mem_singleton] at hk
  rcases hk with (hk | rfl) | hk
  · exact rotLegKeysAt_rotAt leg i j _ _ key hk
  · rfl
  · exact rotLegKeysAt_rotAt leg i j _ _ key hk

theorem rotInclKey_rotAt (i : ℕ) (s : Bool) (np : ℕ) {key : PlusVarKey} (h : key.RotOrTrans i) :
    (rotInclKey i s np key).RotOrTrans i := by
  unfold rotInclKey
  split
  · split_ifs
    · rfl
    · exact h
  · exact h

theorem rotSideInclKeys_rotAt (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature) (i j : ℕ) (s : Bool) (np : ℕ)
    (o : Option (RotSide P)) : ∀ key ∈ rotSideInclKeys leg i j s np o, key.RotOrTrans i := by
  cases o with
  | none => simp [rotSideInclKeys]
  | some sp =>
      intro key hk
      simp only [rotSideInclKeys, List.mem_map] at hk
      obtain ⟨k0, hk0, rfl⟩ := hk
      exact rotInclKey_rotAt i s np (rotOccKeys_rotAt leg i j _ _ k0 hk0)

theorem rotSideAdjKeys_rotAt (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature) (i j : ℕ)
    (o : Option (RotSide P)) : ∀ key ∈ rotSideAdjKeys leg i j o, key.RotOrTrans i := by
  cases o with
  | none => simp [rotSideAdjKeys]
  | some sp => exact rotOccKeys_rotAt leg i j _ _

theorem seamKeys_rotAt (L : List (Bool × ℕ)) (i : ℕ) (jA jI : Bool → ℕ → ℕ) :
    ∀ key ∈ L.flatMap (fun sm => seamKeys i sm.1 sm.2 (jA sm.1 sm.2) (jI sm.1 sm.2)), key.RotOrTrans i := by
  intro key hk
  simp only [List.mem_flatMap, seamKeys, List.mem_cons, List.not_mem_nil, or_false] at hk
  obtain ⟨sm, -, h | h | h⟩ := hk <;> (subst h; rfl)

/-! ## The map of a rotated form -/

set_option maxHeartbeats 2000000 in
/-- **The keyed local tensors of the map of a rotated form at the same lifts**, in the expansion after the sides and
left of the identity of `Y`, in the disc of the node inside the layers of the sides, the seams and the wraps: the
variables of the sides have keys of no local tensor of the disc of the map, and the variables of the layers in front of
the disc of the map are no local tensors keyed as a variable of the expansion. -/
theorem rotMap_core (hpws : ∀ ps, Cat.Listed (Cat.pws ws0 ps)) {xJ G : CExpr P.R.signature}
    {PQ Z : List (ℕ × Bool)} {c₁ c₂ : List Item} {oR oL : Option (RotSide P)}
    {ss : List (Option (RotSide P) × Option (RotSide P))} {dJ : Disc Letter (Section14Composite.Piece P)}
    {kpre kJ lpre dk : List PlusVarKey}
    (R0 : CtxLiftRel X 𝐖 σ F Nt 1 xJ kJ (flatten Cat ws0 (Disc.term 𝐊 dJ)) dk)
    (hcT : plusVarCount (CExpr.comp (.tensor (Cat.idPorts ws0 PQ) (Cat.cupPorts ws0 (dualPorts (Cat.ports ws0 c₁))))
      (.comp (.tensor G (Cat.idPorts ws0 (Cat.ports ws0 c₁)))
        (.comp (.tensor (Cat.idPorts ws0 (dualPorts (Cat.ports ws0 c₁))) (.tensor xJ (Cat.idPorts ws0 (Cat.ports ws0 c₁))))
          (.tensor (Cat.capPorts ws0 (Cat.ports ws0 c₁)) (Cat.idPorts ws0 Z))))) = (kpre ++ kJ).length)
    (hcJ : plusVarCount xJ = kJ.length)
    (hcD : plusVarCount (flatten Cat ws0 (Disc.term 𝐊 (rotDisc' Cat ws0 oR oL ss c₁ c₂ dJ))) = (lpre ++ dk).length)
    (hcdJ : plusVarCount (flatten Cat ws0 (Disc.term 𝐊 dJ)) = dk.length)
    (hTpre : ∀ key ∈ kpre, key ∉ dk)
    (hDpre : ∀ (m : ℕ) (key : PlusVarKey), m < lpre.length → lpre[m]? = some key →
      (CExpr.cocc (flatten Cat ws0 (Disc.term 𝐊 (rotDisc' Cat ws0 oR oL ss c₁ c₂ dJ))))[m]? = some true →
        key ∉ kpre ++ kJ) :
    CtxLiftRel X 𝐖 σ F Nt 1
      (CExpr.comp (.tensor (Cat.idPorts ws0 PQ) (Cat.cupPorts ws0 (dualPorts (Cat.ports ws0 c₁))))
        (.comp (.tensor G (Cat.idPorts ws0 (Cat.ports ws0 c₁)))
          (.comp (.tensor (Cat.idPorts ws0 (dualPorts (Cat.ports ws0 c₁)))
              (.tensor xJ (Cat.idPorts ws0 (Cat.ports ws0 c₁))))
            (.tensor (Cat.capPorts ws0 (Cat.ports ws0 c₁)) (Cat.idPorts ws0 Z)))))
      (kpre ++ kJ) (flatten Cat ws0 (Disc.term 𝐊 (rotDisc' Cat ws0 oR oL ss c₁ c₂ dJ))) (lpre ++ dk) := by
  -- the expansion: the map after the sides, left of the identity of `Y`
  obtain ⟨preT, hT⟩ : ∃ p, CtxShift X 𝐖 σ xJ
      (CExpr.comp (.tensor (Cat.idPorts ws0 PQ) (Cat.cupPorts ws0 (dualPorts (Cat.ports ws0 c₁))))
        (.comp (.tensor G (Cat.idPorts ws0 (Cat.ports ws0 c₁)))
          (.comp (.tensor (Cat.idPorts ws0 (dualPorts (Cat.ports ws0 c₁)))
              (.tensor xJ (Cat.idPorts ws0 (Cat.ports ws0 c₁))))
            (.tensor (Cat.capPorts ws0 (Cat.ports ws0 c₁)) (Cat.idPorts ws0 Z))))) p
      (wordPerm σ (CExpr.ctgt X 𝐖 (Cat.idPorts ws0 (Cat.ports ws0 c₁)))) :=
    ⟨_, (((((CtxShift.tensor_right (X := X) (σ := σ) (ws := 𝐖)
      (pvc_idPorts (Cat := Cat) (ws0 := ws0) (Cat.ports ws0 c₁)) xJ).trans
      (CtxShift.tensor_left (Cat.idPorts ws0 (dualPorts (Cat.ports ws0 c₁))) _)).trans
      (CtxShift.comp_right (z := .tensor (Cat.capPorts ws0 (Cat.ports ws0 c₁)) (Cat.idPorts ws0 Z))
        (by simp [plusVarCount, pvc_idPorts, pvc_capPorts]) _)).trans
      (CtxShift.comp_left (.tensor G (Cat.idPorts ws0 (Cat.ports ws0 c₁))) _)).trans
      (CtxShift.comp_left (.tensor (Cat.idPorts ws0 PQ) (Cat.cupPorts ws0 (dualPorts (Cat.ports ws0 c₁)))) _)).congr_g
      (by group)⟩
  obtain ⟨preD, hD⟩ := ctxShift_rotDisc' (X := X) (σ := σ) hpws oR oL ss c₁ c₂ dJ
  have hkpre : kpre.length = preT := by
    have := hT.1
    rw [hcT, hcJ, List.length_append] at this
    omega
  have hlpre : lpre.length = preD := by
    have := hD.1
    rw [hcD, hcdJ, List.length_append] at this
    omega
  have R1 := R0.shiftT hT hkpre (fun m' key hm' hk m hm _ =>
    absurd (List.mem_of_getElem? hm) (hTpre key (List.mem_of_getElem? hk)))
  have R2 := R1.shiftD hD hlpre (fun m key hm hk ho hmem => absurd hmem (hDpre m key (by omega) hk ho))
  refine R2.congr ?_
  rw [ctgt_idPorts]
  simp only [PlusCatalogue.pws]
  group

set_option maxHeartbeats 4000000 in
/-- **The map of a rotated form as the parts of a node** of the family with the seams, keyed by `rotDiscKeysS`, against
its expansion keyed by `rotTextKeys`. -/
theorem liftParts_rotMap {K : RecordKit} {legT legD : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature}
    {legs : ℕ → Option (List Item × List Item)} {G : List ℕ} {cands : Bool → List Letter}
    (hpws : ∀ ps, Cat.Listed (Cat.pws ws0 ps))
    (env : ℕ → Option (CExpr P.R.signature)) (penv : ℕ → NodeParts P)
    (envK : ℕ → List PlusVarKey) (envKP : ℕ → KeyParts) (i tR tL j k : ℕ)
    (hj : LiftParts Cat ws0 X σ F Nt (env j) (envK j) (penv j) (envKP j))
    (hcT : ∀ x₀, Cat.nodePlus ws0 legT K legs env i (.rotMap tR tL j k) = some x₀ →
      plusVarCount x₀ = (rotTextKeys Cat ws0 legs i tR tL j k envK).length)
    (hcD : ∀ Δ, rotMapDisc' Cat ws0 legD cands K legs (penv j).disc i tR tL j k = some Δ →
      plusVarCount (flatten Cat ws0 (Disc.term 𝐊 Δ)) =
        (rotDiscKeysS Cat ws0 legD K legs seamCtrA seamCtrI i tR tL j k (envKP j).disc).length)
    (hcJ : ∀ xJ, env j = some xJ → plusVarCount xJ = (envK j).length)
    (hcdJ : ∀ dJ, (penv j).disc = some dJ → plusVarCount (flatten Cat ws0 (Disc.term 𝐊 dJ)) = (envKP j).disc.length)
    (hTrot : ∀ x₀, Cat.nodePlus ws0 legT K legs env i (.rotMap tR tL j k) = some x₀ →
      ∀ key ∈ rotTextKeys Cat ws0 legs i tR tL j k envK, ∀ a b c, key ≠ .rot a b c)
    (hside : ∀ key ∈ envK tL ++ envK tR, key ∉ (envKP j).disc)
    (hdk : ∀ key ∈ (envKP j).disc, key.node ≠ i)
    (hkJ : ∀ key ∈ envK j, key.node ≠ i)
    (hDtrans : ∀ Δ, rotMapDisc' Cat ws0 legD cands K legs (penv j).disc i tR tL j k = some Δ →
      ∀ (m : ℕ) (s : Bool) (m₀ : ℕ),
        (rotDiscKeysS Cat ws0 legD K legs seamCtrA seamCtrI i tR tL j k (envKP j).disc)[m]? = some (.trans i s m₀) →
          (CExpr.cocc (flatten Cat ws0 (Disc.term 𝐊 Δ)))[m]? ≠ some true) :
    LiftParts Cat ws0 X σ F Nt (Cat.nodePlus ws0 legT K legs env i (.rotMap tR tL j k))
      (nodeTextKeys Cat ws0 legT K (rotTextKeys Cat ws0 legs) envK i (.rotMap tR tL j k))
      (nodePartsWith Cat ws0 legD K legs G (rotMapDisc' Cat ws0 legD cands K legs) penv i (.rotMap tR tL j k))
      (nodeDiscKeys Cat ws0 legD K legs (rotDiscKeysS Cat ws0 legD K legs seamCtrA seamCtrI) penv envKP i
        (.rotMap tR tL j k)) := by
  rw [nodePartsWith_rotMap]
  simp only [nodeTextKeys, nodeDiscKeys]
  cases hΔ : rotMapDisc' Cat ws0 legD cands K legs (penv j).disc i tR tL j k with
  | none => exact liftParts_none _ _ _
  | some Δ =>
  simp only
  refine liftParts_discParts' (fun x₀ hx => ?_)
  have hcD' := hcD Δ hΔ
  have hDtrans' := hDtrans Δ hΔ
  have hcT' := hcT x₀ hx
  have hTrot' := hTrot x₀ hx
  revert hcD' hDtrans' hcT' hTrot'
  unfold rotMapDisc' at hΔ
  unfold rotDiscKeysS rotTextKeys
  split at hΔ
  · rename_i dJ lR lL lJ e1 e2 e3 e4
    rw [e2, e3, e4]
    split at hΔ
    · rename_i cJ cR cL cLt cRt f1 f2 f3 f4 f5
      simp only [f1, f2, f3, f4, f5]
      split_ifs at hΔ with hn
      split at hΔ
      · rename_i oR oL g1 g2
        obtain ⟨ss, hss, rfl⟩ := Option.map_eq_some_iff.mp hΔ
        simp only [hn, ↓reduceIte, g1, g2]
        intro hcD' hDtrans' hcT' hTrot'
        simp only [PlusCatalogue.nodePlus, e2, e3, e4, f1, f2, f3, f4, f5, Option.bind_some, Option.map_some] at hx
        obtain ⟨xR, hxR, h1⟩ := Option.bind_eq_some_iff.mp hx
        obtain ⟨xL, hxL, h2⟩ := Option.bind_eq_some_iff.mp h1
        obtain ⟨xJ, hxJ, h3⟩ := Option.bind_eq_some_iff.mp h2
        obtain rfl := Option.some.inj h3
        refine rotMap_core hpws (hj.1 xJ dJ hxJ e1) hcT' (hcJ xJ hxJ) ?_ (hcdJ dJ e1) ?_ ?_
        · exact hcD'
        · intro key hk hkd
          have hside' : ∀ (s : Bool) (D : List (ℕ × Bool)) (ok : Bool) (w1 w2 : List Item) (xk : List PlusVarKey),
              (∀ key ∈ xk, key ∉ (envKP j).disc) → key ∈ sideKeys Cat ws0 i s D ok w1 w2 xk → False := by
            intro s D ok w1 w2 xk hxk hmem
            rcases sideKeys_eq_cases Cat ws0 i s D ok w1 w2 xk with h | ⟨n, h⟩ <;> rw [h] at hmem
            · exact hxk key hmem hkd
            · obtain ⟨m, -, -, rfl⟩ := mem_transFKeys' hmem
              exact hdk _ hkd rfl
          rcases List.mem_append.mp hk with h | h
          · exact hside' _ _ _ _ _ _ (fun k hk => hside k (List.mem_append_left _ hk)) h
          · exact hside' _ _ _ _ _ _ (fun k hk => hside k (List.mem_append_right _ hk)) h
        · intro m key hm hk ho hmem
          have hrt : key.RotOrTrans i := by
            have hmemL := List.mem_of_getElem? hk
            simp only [List.mem_append] at hmemL
            rcases hmemL with (((h | h) | h) | h) | h
            · exact rotSideInclKeys_rotAt legD i 0 true _ oR key h
            · exact rotSideInclKeys_rotAt legD i 1 false _ oL key h
            · exact seamKeys_rotAt _ i seamCtrA seamCtrI key h
            · exact rotSideAdjKeys_rotAt legD i 2 oL key h
            · exact rotSideAdjKeys_rotAt legD i 3 oR key h
          cases key with
          | rot a b c => exact hTrot' _ hmem a b c rfl
          | trans a s m₀ =>
              have ha : a = i := hrt
              subst ha
              exact hDtrans' m s m₀ (by rw [List.getElem?_append_left hm]; exact hk) ho
          | _ => exact hrt.elim
      · cases hΔ
    · cases hΔ
  · cases hΔ

end SymPlGH.Paper.Section14Record
