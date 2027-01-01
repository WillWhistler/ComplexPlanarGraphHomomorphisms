module

public import SymPlGH.Paper.Section14PlusReadLiftWraps
public import SymPlGH.Paper.Section14PlusLiftRotMap

/-!
# The keyed readers of the map of a rotated form (proof of Lemma 14.36, with Lemma 14.43)

In the expansion the map `φ` of a rotated form sits left of the identity of the string `Y` of the ports of its first
items, after the sides; in the disc of the node it sits inside the layers of the sides, the seams and the wraps, which
together put `Y` to its right (`ctxShift_rotDisc'`). So the keyed readers of `φ` sit at the same lifts in both. The
readers of the sides of the expansion (after the transports past the ports) and the readers of the inclusions and of
the seams of the disc carry the same keys `.trans i s t`; where their right contexts have the same permutation
(`hpair`), every keyed reader of the node sits at the same lift on both sides (`readRotMap_core`, `readParts_rotMap`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Composite SymPlGH.Evaluation.Odd.Record

attribute [local instance] Classical.propDecidable

variable {P : PlusData} {Cat : PlusCatalogue P} {ws0 : WordProgram} {X : CompressedExpansion P.R.signature}
  {H : Type} [Group H] {σ : Fin P.R.letters → H} {F : PlusVarKey → Prop}

set_option quotPrecheck false
set_option hygiene false

/-- The program of the expansion. -/
local notation "𝐖" => Cat.plusProgram ws0
/-- The kinds of the parts. -/
local notation "𝐊" => plusKinds Cat ws0

set_option maxHeartbeats 2000000 in
/-- **The keyed readers of the map of a rotated form at the same lifts**: the map and the disc of the map related, the
variables of the sides with keys of no variable of the disc of the map, the variables of the layers of the disc with
keys of no variable of the map, and the pairs of the sides and the layers at right contexts of the same
permutation. -/
theorem readRotMap_core (hpws : ∀ ps, Cat.Listed (Cat.pws ws0 ps)) {xJ G : CExpr P.R.signature}
    {PQ Z : List (ℕ × Bool)} {c₁ c₂ : List Item} {oR oL : Option (RotSide P)}
    {ss : List (Option (RotSide P) × Option (RotSide P))} {dJ : Disc Letter (Section14Composite.Piece P)}
    {kpre kJ lpre dk : List PlusVarKey}
    (R0 : CtxReadRel X 𝐖 σ F 1 xJ kJ (flatten Cat ws0 (Disc.term 𝐊 dJ)) dk)
    (hcT : plusVarCount (CExpr.comp (.tensor (Cat.idPorts ws0 PQ) (Cat.cupPorts ws0 (dualPorts (Cat.ports ws0 c₁))))
      (.comp (.tensor G (Cat.idPorts ws0 (Cat.ports ws0 c₁)))
        (.comp (.tensor (Cat.idPorts ws0 (dualPorts (Cat.ports ws0 c₁))) (.tensor xJ (Cat.idPorts ws0 (Cat.ports ws0 c₁))))
          (.tensor (Cat.capPorts ws0 (Cat.ports ws0 c₁)) (Cat.idPorts ws0 Z))))) = (kpre ++ kJ).length)
    (hcJ : plusVarCount xJ = kJ.length)
    (hcD : plusVarCount (flatten Cat ws0 (Disc.term 𝐊 (rotDisc' Cat ws0 oR oL ss c₁ c₂ dJ))) = (lpre ++ dk).length)
    (hcdJ : plusVarCount (flatten Cat ws0 (Disc.term 𝐊 dJ)) = dk.length)
    (hTpre : ∀ key ∈ kpre, key ∉ dk)
    (hDpre : ∀ key ∈ lpre, key ∉ kJ)
    (hpair : ∀ (m m' : ℕ) (key : PlusVarKey), m < lpre.length → m' < kpre.length →
      (lpre ++ dk)[m]? = some key → (kpre ++ kJ)[m']? = some key →
      (CExpr.cocc (flatten Cat ws0 (Disc.term 𝐊 (rotDisc' Cat ws0 oR oL ss c₁ c₂ dJ))))[m]? = some false →
      wordPerm σ ((CExpr.cctx X 𝐖 (flatten Cat ws0 (Disc.term 𝐊 (rotDisc' Cat ws0 oR oL ss c₁ c₂ dJ)))).getD m []) =
        wordPerm σ ((CExpr.cctx X 𝐖 (CExpr.comp (.tensor (Cat.idPorts ws0 PQ)
          (Cat.cupPorts ws0 (dualPorts (Cat.ports ws0 c₁))))
          (.comp (.tensor G (Cat.idPorts ws0 (Cat.ports ws0 c₁)))
            (.comp (.tensor (Cat.idPorts ws0 (dualPorts (Cat.ports ws0 c₁)))
                (.tensor xJ (Cat.idPorts ws0 (Cat.ports ws0 c₁))))
              (.tensor (Cat.capPorts ws0 (Cat.ports ws0 c₁)) (Cat.idPorts ws0 Z)))))).getD m' [])) :
    CtxReadRel X 𝐖 σ F 1
      (CExpr.comp (.tensor (Cat.idPorts ws0 PQ) (Cat.cupPorts ws0 (dualPorts (Cat.ports ws0 c₁))))
        (.comp (.tensor G (Cat.idPorts ws0 (Cat.ports ws0 c₁)))
          (.comp (.tensor (Cat.idPorts ws0 (dualPorts (Cat.ports ws0 c₁)))
              (.tensor xJ (Cat.idPorts ws0 (Cat.ports ws0 c₁))))
            (.tensor (Cat.capPorts ws0 (Cat.ports ws0 c₁)) (Cat.idPorts ws0 Z)))))
      (kpre ++ kJ) (flatten Cat ws0 (Disc.term 𝐊 (rotDisc' Cat ws0 oR oL ss c₁ c₂ dJ))) (lpre ++ dk) := by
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
  have hg : wordPerm σ (CExpr.ctgt X 𝐖 (Cat.idPorts ws0 (Cat.ports ws0 c₁))) =
      wordPerm σ ((Cat.pws ws0 (Cat.ports ws0 c₁)).map X.letterOf) := by
    rw [ctgt_idPorts]; rfl
  intro m m' key hm hm' hlm hkm hF ho
  by_cases hmp : m < lpre.length <;> by_cases hmp' : m' < kpre.length
  · rw [one_mul]
    exact hpair m m' key hmp hmp' hlm hkm ho
  · rw [List.getElem?_append_left hmp] at hlm
    rw [List.getElem?_append_right (by omega)] at hkm
    exact absurd (List.mem_of_getElem? hkm) (hDpre key (List.mem_of_getElem? hlm))
  · rw [List.getElem?_append_right (by omega)] at hlm
    rw [List.getElem?_append_left hmp'] at hkm
    exact absurd (List.mem_of_getElem? hlm) (hTpre key (List.mem_of_getElem? hkm))
  · push Not at hmp hmp'
    obtain ⟨m₀, rfl⟩ : ∃ m₀, m = preD + m₀ := ⟨m - preD, by omega⟩
    obtain ⟨m₀', rfl⟩ : ∃ m₀', m' = preT + m₀' := ⟨m' - preT, by omega⟩
    rw [List.getElem?_append_right (by omega), hlpre, Nat.add_sub_cancel_left] at hlm
    rw [List.getElem?_append_right (by omega), hkpre, Nat.add_sub_cancel_left] at hkm
    have hm₀ : m₀ < plusVarCount (flatten Cat ws0 (Disc.term 𝐊 dJ)) := by rw [hD.1] at hm; omega
    have hm₀' : m₀' < plusVarCount xJ := by rw [hT.1] at hm'; omega
    have ho' : (CExpr.cocc (flatten Cat ws0 (Disc.term 𝐊 dJ)))[m₀]? = some false := by
      rw [cocc_eq_leaves, ← hD.2.1, List.map_drop, List.getElem?_drop, ← cocc_eq_leaves]; exact ho
    rw [hD.2.2 m₀ hm₀, hT.2.2 m₀' hm₀', R0 m₀ m₀' key hm₀ hm₀' hlm hkm hF ho', hg]
    group

set_option maxHeartbeats 4000000 in
/-- **The map of a rotated form as the parts of a node** of the family with the seams, keyed by `rotDiscKeysS`, against
its expansion keyed by `rotTextKeys`, the readers with the keys `.trans i s t` of the two at right contexts of the same
permutation. -/
theorem readParts_rotMap {K : RecordKit} {legT legD : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature}
    {legs : ℕ → Option (List Item × List Item)} {G : List ℕ} {cands : Bool → List Letter}
    (hpws : ∀ ps, Cat.Listed (Cat.pws ws0 ps))
    (env : ℕ → Option (CExpr P.R.signature)) (penv : ℕ → NodeParts P)
    (envK : ℕ → List PlusVarKey) (envKP : ℕ → KeyParts) (i tR tL j k : ℕ)
    (hj : ReadParts Cat ws0 X σ F (env j) (envK j) (penv j) (envKP j))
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
    (hpair : ∀ x₀ Δ, Cat.nodePlus ws0 legT K legs env i (.rotMap tR tL j k) = some x₀ →
      rotMapDisc' Cat ws0 legD cands K legs (penv j).disc i tR tL j k = some Δ →
      ∀ (m m' : ℕ) (s : Bool) (t : ℕ),
        (rotDiscKeysS Cat ws0 legD K legs seamCtrA seamCtrI i tR tL j k (envKP j).disc)[m]? = some (.trans i s t) →
        (rotTextKeys Cat ws0 legs i tR tL j k envK)[m']? = some (.trans i s t) →
        (CExpr.cocc (flatten Cat ws0 (Disc.term 𝐊 Δ)))[m]? = some false →
        wordPerm σ ((CExpr.cctx X 𝐖 (flatten Cat ws0 (Disc.term 𝐊 Δ))).getD m []) =
          wordPerm σ ((CExpr.cctx X 𝐖 x₀).getD m' [])) :
    ReadParts Cat ws0 X σ F (Cat.nodePlus ws0 legT K legs env i (.rotMap tR tL j k))
      (nodeTextKeys Cat ws0 legT K (rotTextKeys Cat ws0 legs) envK i (.rotMap tR tL j k))
      (nodePartsWith Cat ws0 legD K legs G (rotMapDisc' Cat ws0 legD cands K legs) penv i (.rotMap tR tL j k))
      (nodeDiscKeys Cat ws0 legD K legs (rotDiscKeysS Cat ws0 legD K legs seamCtrA seamCtrI) penv envKP i
        (.rotMap tR tL j k)) := by
  rw [nodePartsWith_rotMap]
  simp only [nodeTextKeys, nodeDiscKeys]
  cases hΔ : rotMapDisc' Cat ws0 legD cands K legs (penv j).disc i tR tL j k with
  | none => exact readParts_none _ _ _
  | some Δ =>
  simp only
  refine readParts_discParts' (fun x₀ hx => ?_)
  have hcD' := hcD Δ hΔ
  have hpair' := hpair x₀ Δ hx hΔ
  have hcT' := hcT x₀ hx
  have hTrot' := hTrot x₀ hx
  revert hcD' hpair' hcT' hTrot'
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
        intro hcD' hpair' hcT' hTrot'
        simp only [PlusCatalogue.nodePlus, e2, e3, e4, f1, f2, f3, f4, f5, Option.bind_some, Option.map_some] at hx
        obtain ⟨xR, hxR, h1⟩ := Option.bind_eq_some_iff.mp hx
        obtain ⟨xL, hxL, h2⟩ := Option.bind_eq_some_iff.mp h1
        obtain ⟨xJ, hxJ, h3⟩ := Option.bind_eq_some_iff.mp h2
        obtain rfl := Option.some.inj h3
        have hrt : ∀ key ∈ rotSideInclKeys legD i 0 true (Cat.ports ws0 cJ.1).length oR ++
            rotSideInclKeys legD i 1 false (Cat.ports ws0 cJ.1).length oL ++
            (seamOrder (rotPorts Cat ws0 cJ.1).length oR.isSome oL.isSome).flatMap
              (fun sm => seamKeys i sm.1 sm.2 (seamCtrA sm.1 sm.2) (seamCtrI sm.1 sm.2)) ++
            rotSideAdjKeys legD i 2 oL ++ rotSideAdjKeys legD i 3 oR, key.RotOrTrans i := by
          intro key hmemL
          simp only [List.mem_append] at hmemL
          rcases hmemL with (((h | h) | h) | h) | h
          · exact rotSideInclKeys_rotAt legD i 0 true _ oR key h
          · exact rotSideInclKeys_rotAt legD i 1 false _ oL key h
          · exact seamKeys_rotAt _ i seamCtrA seamCtrI key h
          · exact rotSideAdjKeys_rotAt legD i 2 oL key h
          · exact rotSideAdjKeys_rotAt legD i 3 oR key h
        refine readRotMap_core hpws (hj.1 xJ dJ hxJ e1) hcT' (hcJ xJ hxJ) hcD' (hcdJ dJ e1) ?_ ?_ ?_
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
        · intro key hk hkJ'
          have h1 := hrt key hk
          have h2 := hkJ key hkJ'
          cases key with
          | rot a b c => exact h2 h1
          | trans a s t => exact h2 h1
          | _ => exact h1.elim
        · intro m m' key hm hm' hlm hkm ho
          have hrtk : key.RotOrTrans i := hrt key (by
            rw [List.getElem?_append_left hm] at hlm; exact List.mem_of_getElem? hlm)
          cases key with
          | rot a b c => exact absurd rfl (hTrot' _ (List.mem_of_getElem? hkm) a b c)
          | trans a s t =>
              have ha : a = i := hrtk
              subst ha
              exact hpair' m m' s t hlm hkm ho
          | _ => exact hrtk.elim
      · cases hΔ
    · cases hΔ
  · cases hΔ

end SymPlGH.Paper.Section14Record
