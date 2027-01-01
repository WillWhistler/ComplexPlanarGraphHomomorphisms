module

public import SymPlGH.Paper.Section14PlusDetachedTree
public import SymPlGH.Paper.Section14PlusDetachedExpand
public import SymPlGH.Paper.Section14RecordPlusValueTrees
public import SymPlGH.Paper.Section14PlusDenEq

/-!
# A listed readout of a detached tree: its disc simulates its bent map (proof of Lemma 14.36, with Lemma 14.43)

The disc of a listed readout without absorbed crossings is the readout with the loop passing its string, then the cap of
the dual colour with the loop, followed by the identities of its front (`readDisc0`); its bent map is the readout between
the dual colour and the loop, then the loop passing the string, then the cap. Both read the readout with its legs at the
same lift, and the rest are the same parts: by the interchange beside an identity on the left they have the same summed
terms at the unit (`treeSim_readout_zero`).

* `idPorts_expand`: the expansion of the identity of a list of ports is an expression of value one.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Composite
open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Record.RecordDatum

attribute [local instance] Classical.propDecidable

variable {n : ℕ} {S : CouponSignature n} {d : ℕ}

/-- The value of a tensor product of two maps of value one is one. -/
theorem value_tensor_one (dim : Fin n → ℕ) {𝕜 : Type} [CommRing 𝕜]
    (mat : ∀ k, Matrix (WordIdx dim (S.output k)) (WordIdx dim (S.input k)) 𝕜) {u u' : List (Fin n)}
    (f : Expr S u u) (g : Expr S u' u') (hf : Expr.value dim mat f = 1) (hg : Expr.value dim mat g = 1) :
    Expr.value dim mat (Expr.tensor f g) = 1 := by
  simp only [Expr.value, hf, hg, Matrix.one_kronecker_one, Matrix.submatrix_one_equiv]


/-- The codes of a node cut off at its arity, where the second arm carries none past its arity. -/
theorem cutCodes_nodeCodes_tensor {u v u' v' : List (Fin n)} (f : Expr S u v) (g : Expr S u' v')
    (c₁ c₂ : ℕ → Option (Fin d)) (h₂ : ∀ j, Expr.arity g ≤ j → c₂ j = none) :
    cutCodes (Expr.arity (Expr.tensor f g)) (nodeCodes (Expr.arity f) c₁ c₂) = nodeCodes (Expr.arity f) c₁ c₂ := by
  funext J
  have ha : Expr.arity (Expr.tensor f g) = 1 + Expr.arity f + Expr.arity g := rfl
  unfold cutCodes
  by_cases hJ : J < Expr.arity (Expr.tensor f g)
  · rw [if_pos hJ]
  · rw [if_neg hJ]
    cases J with
    | zero => omega
    | succ j =>
      simp only [nodeCodes]
      rw [if_neg (by omega), h₂ _ (by omega)]

/-- The codes read from a valuation vanish past the arity. -/
theorem keyCodesL_of_ge (Dt : PTData S d) {c : CExpr S} {X : CompressedExpansion S} {ws : WordProgram}
    {u v : List (Fin n)} {e : Expr S u v} {ps : List ℕ} (h : CExpr.expandVars X ws c = some (⟨u, v, e⟩, ps))
    (ρ : Dt.H) (α : PlusVarKey → Option (Fin d)) (ks : List PlusVarKey) :
    ∀ j, Expr.arity e ≤ j → Dt.keyCodesL ρ e α ks ps j = none := by
  intro j hj
  rw [keyCodesL_eq, coordKey_of_ge (lt_of_expand h) hj]
  rfl

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram)

/-- **The expansion of the identity of a list of ports has value one.** -/
theorem idPorts_expand (X : CompressedExpansion P.R.signature) (ws' : WordProgram) (dim : Fin P.R.letters → ℕ)
    {𝕜 : Type} [CommRing 𝕜]
    (mat : ∀ k, Matrix (WordIdx dim (P.R.signature.output k)) (WordIdx dim (P.R.signature.input k)) 𝕜) :
    ∀ (ps : List (ℕ × Bool)) {E : Σ u v, Expr P.R.signature u v} {p : List ℕ},
      CExpr.expandVars X ws' (Cat.idPorts ws ps) = some (E, p) →
        ∃ (w : List (Fin P.R.letters)) (e : Expr P.R.signature w w), E = ⟨w, w, e⟩ ∧ p = [] ∧
          Expr.value dim mat e = 1
  | [], E, p, h => by
      simp only [PlusCatalogue.idPorts, CExpr.expandVars, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨_, _, rfl, rfl, rfl⟩
  | [q], E, p, h => by
      simp only [PlusCatalogue.idPorts, CExpr.expandVars, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨_, _, rfl, rfl, rfl⟩
  | q :: q' :: ps, E, p, h => by
      rw [show Cat.idPorts ws (q :: q' :: ps) = .tensor (.identity q) (Cat.idPorts ws (q' :: ps)) from rfl] at h
      simp only [CExpr.expandVars] at h
      split at h
      · rename_i u₁ v₁ e₁ pf u₂ v₂ e₂ pg hf hg
        simp only [Option.some.injEq, Prod.mk.injEq] at h hf
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨hE, rfl⟩ := hf
        obtain ⟨rfl, hE⟩ := Sigma.mk.inj_iff.mp hE
        obtain ⟨rfl, hE⟩ := Sigma.mk.inj_iff.mp (eq_of_heq hE)
        obtain ⟨w, e, hE', rfl, hv⟩ := idPorts_expand X ws' dim mat (q' :: ps) hg
        obtain ⟨rfl, hE'⟩ := Sigma.mk.inj_iff.mp hE'
        obtain ⟨rfl, hE'⟩ := Sigma.mk.inj_iff.mp (eq_of_heq hE')
        have he₂ := eq_of_heq hE'
        subst he₂
        have he₁ := eq_of_heq hE
        subst he₁
        refine ⟨_, _, rfl, rfl, value_tensor_one dim mat _ _ rfl hv⟩
      · simp at h

variable (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature) (Dt : PTData P.R.signature d)
  (X : CompressedExpansion P.R.signature) (i : ℕ) (s : Bool)

/-- The summed term at the unit of an expansion of value one without codes is one. -/
theorem den_one_of_value {w : List (Fin P.R.letters)} (e : Expr P.R.signature w w)
    (hv : Expr.value Dt.dim Dt.mat e = 1) (ρ : Dt.H) : Dt.den ρ e noCodes = 1 := by
  unfold PTData.den
  let _ := Dt.grp
  exact partDen_free_one Dt.R Dt.laws Dt.dim Dt.σ Dt.P Dt.mat Dt.B Dt.Θ Dt.code Dt.hr Dt.complete
    Dt.readers_complete ρ hv

/-- The expansion of an identity. -/
theorem expand_identity (ws' : WordProgram) (q : ℕ × Bool) {E : Σ u v, Expr P.R.signature u v} {p : List ℕ}
    (h : CExpr.expandVars X ws' (.identity q) = some (E, p)) :
    E = ⟨_, _, Expr.id ((portWordAt ws' q).map X.letterOf)⟩ ∧ p = [] := by
  simp only [CExpr.expandVars, Option.some.injEq, Prod.mk.injEq] at h
  exact ⟨h.1.symm, h.2.symm⟩

/-- **The disc of a listed readout without absorbed crossings simulates its bent map.** -/
theorem treeSim_readout_zero (x k p j : ℕ) : TreeSim Cat ws leg Dt X i s (.readout x k p 0) j := by
  intro G Δ j' φ j'' l hD hφ hl _ _
  simp only [detTree, detRead, Option.map_map, Option.map_eq_some_iff, Function.comp_def, Prod.mk.injEq] at hD
  obtain ⟨e, he, rfl, -⟩ := hD
  simp only [PlusCatalogue.treeMap, PlusCatalogue.readoutMap, Option.map_eq_some_iff, Prod.mk.injEq] at hφ
  obtain ⟨φ', hφ', rfl, -⟩ := hφ
  rw [he] at hφ'
  cases hφ'
  simp only [RTree.items, Option.some.injEq] at hl
  subst hl
  have hY : Cat.ports ws (dualItems [Item.node p false]) = [(Cat.flatAddr ws p, true)] := by
    simp [dualItems, Item.dual, PlusCatalogue.ports, PlusCatalogue.itemPorts]
  rw [hY]
  set K := (treeKeys Cat leg i s (.readout x k p 0) j).1 with hK
  have hKe : plusVarCount e = K.length := by
    rw [hK]
    exact plusVarCount_occAt Cat ws he
  intro uT vT uD vD eT eD psT psD hT hD
  -- the disc, written out
  have hDf : flatten Cat ws (Disc.term (plusKinds Cat ws) (readDisc0 Cat ws s k p e)) =
      .comp (.comp (.tensor (.identity (Cat.colourPort ws s true))
          (.comp (.tensor e (.identity (Cat.colourPort ws s false)))
            (Cat.crossLeft ws s false [(Cat.flatAddr ws p, true)])))
        (.tensor (.cap (Cat.colourPort ws s false)) (.identity (Cat.flatAddr ws p, true))))
        (.tensor (Cat.idPorts ws (Section14Composite.leafPorts Cat ws (Cat.wl (Cat.readoutWire s k)))) (Cat.idPorts ws (Section14Composite.leafPorts Cat ws []))) :=
    rfl
  rw [hDf] at hD
  -- the bent map
  have hTf : bentE Cat ws s [(Cat.flatAddr ws p, true)] e =
      .comp (.tensor (.identity (Cat.colourPort ws s true)) (.tensor e (.identity (Cat.colourPort ws s false))))
        (.comp (.tensor (.identity (Cat.colourPort ws s true)) (Cat.crossLeft ws s false [(Cat.flatAddr ws p, true)]))
          (.tensor (.cap (Cat.colourPort ws s false)) (.identity (Cat.flatAddr ws p, true)))) := rfl
  rw [hTf] at hT
  have h0cl : plusVarCount (Cat.crossLeft ws s false [(Cat.flatAddr ws p, true)]) = 0 :=
    plusVarCount_crossLeft Cat ws s false _
  -- D, arm by arm
  obtain ⟨vR, eR, eTl, pR, pTl, hR, hTl, rfl, rfl, hdD⟩ := den_comp_keys Dt hD K []
    (by simp [plusVarCount, hKe, h0cl])
  obtain ⟨vA', eA', eDT', pA', pDT', hA', hDT', rfl, rfl, hdR⟩ := den_comp_keys Dt hR K []
    (by simp [plusVarCount, hKe, h0cl])
  obtain ⟨w₁, w₂, w₃, w₄, eI', eRP, pI', pRP, rfl, rfl, hI', hRP, heA', rfl⟩ := cexpand_tensor_inv hA'
  obtain ⟨hIE', rfl⟩ := expand_identity X _ _ hI'
  obtain ⟨rfl, hIE'⟩ := Sigma.mk.inj_iff.mp hIE'
  obtain ⟨rfl, hIE'⟩ := Sigma.mk.inj_iff.mp (eq_of_heq hIE')
  cases eq_of_heq hIE'
  cases eq_of_heq heA'
  obtain ⟨wX, eX, eCL, pX, pCL, hX, hCL, rfl, rfl⟩ := cexpand_comp_inv hRP
  obtain ⟨y₁, y₂, y₃, y₄, eT₁, eT₂, pT₁, pT₂, rfl, rfl, hT₁, hT₂, heTl, rfl⟩ := cexpand_tensor_inv hTl
  obtain ⟨o₁, f₁, hf₁, rfl, hv₁⟩ := idPorts_expand Cat ws X _ Dt.dim Dt.mat _ hT₁
  obtain ⟨o₂, f₂, hf₂, rfl, hv₂⟩ := idPorts_expand Cat ws X _ Dt.dim Dt.mat _ hT₂
  obtain ⟨rfl, hf₁⟩ := Sigma.mk.inj_iff.mp hf₁
  obtain ⟨rfl, hf₁⟩ := Sigma.mk.inj_iff.mp (eq_of_heq hf₁)
  cases eq_of_heq hf₁
  obtain ⟨rfl, hf₂⟩ := Sigma.mk.inj_iff.mp hf₂
  obtain ⟨rfl, hf₂⟩ := Sigma.mk.inj_iff.mp (eq_of_heq hf₂)
  cases eq_of_heq hf₂
  cases eq_of_heq heTl
  -- T, arm by arm, its parts being those of D
  obtain ⟨vA, eA, eB, pA, pB, hA, hB, rfl, rfl, hdT⟩ := den_comp_keys Dt hT K []
    (by simp [plusVarCount, hKe])
  have hAe : CExpr.expandVars X (Cat.plusProgram ws)
      (.tensor (.identity (Cat.colourPort ws s true)) (.tensor e (.identity (Cat.colourPort ws s false)))) =
      some (⟨_, _, Expr.tensor (Expr.id ((portWordAt (Cat.plusProgram ws) (Cat.colourPort ws s true)).map X.letterOf))
        eX⟩, armCoords 1 [] pX) := by
    rw [CExpr.expandVars, hX]
    rfl
  rw [hAe] at hA
  simp only [Option.some.injEq, Prod.mk.injEq] at hA
  obtain ⟨hAE, rfl⟩ := hA
  obtain ⟨rfl, hAE⟩ := Sigma.mk.inj_iff.mp hAE
  obtain ⟨rfl, hAE⟩ := Sigma.mk.inj_iff.mp (eq_of_heq hAE)
  cases eq_of_heq hAE
  obtain rfl : pCL = [] := ps_nil_of_expand hCL h0cl
  obtain rfl : pDT' = [] := ps_nil_of_expand hDT' (by simp [plusVarCount])
  have hBe : CExpr.expandVars X (Cat.plusProgram ws)
      (.comp (.tensor (.identity (Cat.colourPort ws s true)) (Cat.crossLeft ws s false [(Cat.flatAddr ws p, true)]))
        (.tensor (.cap (Cat.colourPort ws s false)) (.identity (Cat.flatAddr ws p, true)))) =
      some (⟨_, _, Expr.comp (Expr.tensor (Expr.id ((portWordAt (Cat.plusProgram ws)
        (Cat.colourPort ws s true)).map X.letterOf)) eCL) eDT'⟩,
        armCoords (Expr.arity (Expr.tensor (Expr.id ((portWordAt (Cat.plusProgram ws)
          (Cat.colourPort ws s true)).map X.letterOf)) eCL)) (armCoords 1 [] []) []) := by
    rw [CExpr.expandVars, hDT']
    simp only [CExpr.expandVars, hCL]
    simp [armCoords, castSource]
  rw [hBe] at hB
  simp only [Option.some.injEq, Prod.mk.injEq] at hB
  obtain ⟨hBE, rfl⟩ := hB
  obtain ⟨-, hBE⟩ := Sigma.mk.inj_iff.mp hBE
  obtain ⟨rfl, hBE⟩ := Sigma.mk.inj_iff.mp (eq_of_heq hBE)
  cases eq_of_heq hBE
  have hKX : plusVarCount (.tensor e (.identity (Cat.colourPort ws s false)) : CExpr P.R.signature) = K.length := by
    simp [plusVarCount, hKe]
  have hId : ∀ q : ℕ × Bool, CExpr.expandVars X (Cat.plusProgram ws) (.identity q) =
      some (⟨_, _, Expr.id ((portWordAt (Cat.plusProgram ws) q).map X.letterOf)⟩, []) := fun q => rfl
  refine ⟨rfl, rfl, fun ρ α => heq_of_eq ?_⟩
  have eT' := hdT ρ α
  have eD' := hdD ρ α
  have eR' := hdR ρ α
  simp only [List.append_nil] at eT' eD' eR'
  rw [eT', eD', eR']
  -- the codes of the readout beside the dual colour
  have cA := keys_tensor_nodeCodes Dt (hId (Cat.colourPort ws s true)) hX [] K rfl ρ α
  have cA' := keys_tensor_nodeCodes Dt (hId (Cat.colourPort ws s true)) hRP [] K rfl ρ α
  have cRP := keys_comp_nodeCodes Dt hX hCL K [] hKX ρ α
  simp only [List.nil_append, List.append_nil, keyCodesL_nil] at cA cA' cRP
  have ha1 : ∀ w : List (Fin P.R.letters), Expr.arity (Expr.id (S := P.R.signature) w) = 1 := fun _ => rfl
  rw [ha1] at cA
  rw [cA, cA', cRP, keyCodesL_nil, keyCodesL_nil, keyCodesL_nil]
  rw [ha1]
  unfold PTData.den
  let _ := Dt.grp
  rw [partDen_tensor_id_comp Dt.R Dt.laws Dt.dim Dt.σ Dt.P Dt.mat Dt.B Dt.Θ Dt.code Dt.hr Dt.complete
      Dt.readers_complete ρ eX eCL _ _,
    partDen_comp_den Dt.R Dt.laws Dt.dim Dt.σ Dt.P Dt.mat Dt.B Dt.Θ Dt.code Dt.hr Dt.complete ρ _ _ _ rfl,
    partDen_comp_den Dt.R Dt.laws Dt.dim Dt.σ Dt.P Dt.mat Dt.B Dt.Θ Dt.code Dt.hr Dt.complete ρ _ _ _ rfl,
    cArmL_nodeCodes _ rfl, cArmR_nodeCodes _ rfl, cArmL_noCodes, cArmR_noCodes,
    nodeCodes_noCodes']
  have hcut := cutCodes_nodeCodes_tensor (Expr.id ((portWordAt (Cat.plusProgram ws) (Cat.colourPort ws s true)).map
    X.letterOf)) eX noCodes _ (keyCodesL_of_ge Dt hX ρ α K)
  rw [ha1] at hcut
  rw [hcut]
  have h1 := den_one_of_value Dt _ (value_tensor_one Dt.dim Dt.mat _ _ hv₁ hv₂) ρ
  unfold PTData.den at h1
  rw [h1, Matrix.one_mul, Matrix.mul_assoc]

/-! ## The string of a bent map read through other ports -/

/-- **The part of a bent map after the map**: the loop passing the string from its right, then the cap of the dual
colour with the loop. -/
def bentFree (s : Bool) (Y : List (ℕ × Bool)) : CExpr P.R.signature :=
  .comp (.tensor (.identity (Cat.colourPort ws s true)) (Cat.crossLeft ws s false Y))
    (.tensor (.cap (Cat.colourPort ws s false)) (Cat.idPorts ws Y))

/-- **Two lists of ports give the same free part of a bent map**: wherever the part through `Y'` expands, the part
through `Y` expands between the same words with the same value. -/
def BentFreeCongr (s : Bool) (Y Y' : List (ℕ × Bool)) : Prop :=
  ∀ (u v : List (Fin P.R.letters)) (e : Expr P.R.signature u v) (ps : List ℕ),
    CExpr.expandVars X (Cat.plusProgram ws) (bentFree Cat ws s Y') = some (⟨u, v, e⟩, ps) →
      ∃ (e₀ : Expr P.R.signature u v) (ps₀ : List ℕ),
        CExpr.expandVars X (Cat.plusProgram ws) (bentFree Cat ws s Y) = some (⟨u, v, e₀⟩, ps₀) ∧
          Expr.value Dt.dim Dt.mat e₀ = Expr.value Dt.dim Dt.mat e

/-- **A bent map may be read through other ports of the same free part.** -/
theorem denSim_bent_congr {Y Y' : List (ℕ × Bool)} (hY : BentFreeCongr Cat ws Dt X s Y Y')
    (hfY : plusVarCount (bentFree Cat ws s Y) = 0) (hfY' : plusVarCount (bentFree Cat ws s Y') = 0)
    {φ : CExpr P.R.signature} {K : List PlusVarKey} {cD : CExpr P.R.signature} (hφ : plusVarCount φ = K.length)
    (h : DenSim Dt X (Cat.plusProgram ws) (bentE Cat ws s Y φ) K cD K) :
    DenSim Dt X (Cat.plusProgram ws) (bentE Cat ws s Y' φ) K cD K := by
  intro uT vT uD vD eT eD psT psD hT hD
  have hbY' : bentE Cat ws s Y' φ = .comp (.tensor (.identity (Cat.colourPort ws s true))
      (.tensor φ (.identity (Cat.colourPort ws s false)))) (bentFree Cat ws s Y') := rfl
  rw [hbY'] at hT
  have hkA : plusVarCount (.tensor (.identity (Cat.colourPort ws s true))
      (.tensor φ (.identity (Cat.colourPort ws s false))) : CExpr P.R.signature) = K.length := by
    simp [plusVarCount, hφ]
  obtain ⟨vA, eA, eF', pA, pF', hA, hF', rfl, rfl, hdT⟩ := den_comp_keys Dt hT K [] hkA
  obtain ⟨eF, pF, hF, hval⟩ := hY vA vT eF' pF' hF'
  have hT₀ : CExpr.expandVars X (Cat.plusProgram ws) (bentE Cat ws s Y φ) =
      some (⟨uT, vT, Expr.comp eA eF⟩, armCoords (Expr.arity eA) pA pF) := by
    rw [show bentE Cat ws s Y φ = .comp (.tensor (.identity (Cat.colourPort ws s true))
      (.tensor φ (.identity (Cat.colourPort ws s false)))) (bentFree Cat ws s Y) from rfl,
      CExpr.expandVars, hA, hF]
    simp [armCoords, castSource]
  obtain ⟨rfl, rfl, hden⟩ := h uT vT uD vD _ eD _ psD hT₀ hD
  refine ⟨rfl, rfl, fun ρ α => ?_⟩
  have e₁ := hdT ρ α
  have e₀ := den_comp_of_expand Dt hA hF K [] hkA ρ α
  simp only [List.append_nil] at e₁ e₀
  rw [e₁, keyCodesL_nil]
  refine HEq.trans (heq_of_eq ?_) (hden ρ α)
  rw [e₀, keyCodesL_nil]
  congr 1
  unfold PTData.den
  let _ := Dt.grp
  rw [show (noCodes : ℕ → Option (Fin d)) = fun _ => none from rfl,
    partDen_free_congr Dt.R Dt.laws Dt.dim Dt.σ Dt.P Dt.mat Dt.B Dt.Θ Dt.code Dt.hr Dt.complete Dt.readers_complete ρ
      hval.symm]

/-- The free part of a bent map has no variables. -/
theorem plusVarCount_bentFree (s : Bool) (Y : List (ℕ × Bool)) : plusVarCount (bentFree Cat ws s Y) = 0 := by
  simp [bentFree, plusVarCount, plusVarCount_crossLeft, plusVarCount_idPorts]

/-- **The case of a listed readout**, with its absorbed crossings: from the core of the case of a crossing and the free
parts of the bent maps read through the string of the readout and through its three blocks. -/
theorem readoutCase_of (hB : Backward ws) (hcore : CrossCore Cat ws Dt X s)
    (hport : ∀ (c : RTree) (lc : List Item), c.items = some lc → c.NodesBelow ws.length →
      ∀ q ∈ Cat.ports ws (dualItems lc), Cat.PortOK ws q)
    (hports : ∀ (P' : ℕ) (xz : ℕ × ℕ), readoutSplit ws P' = some xz →
      Cat.flatW (ws.word P') = WordNode.dualWord (Cat.flatW (ws.word xz.1)) ++
        (Cat.flatW (ws.word xz.2) ++ Cat.flatW (ws.word xz.1)) →
      BentFreeCongr Cat ws Dt X s
        [(Cat.flatAddr ws xz.1, true), (Cat.flatAddr ws xz.2, true), (Cat.flatAddr ws xz.1, false)]
        [(Cat.flatAddr ws P', true)]) :
    ReadoutCase Cat ws leg Dt X i s := by
  intro x k p dd
  induction dd generalizing p with
  | zero => exact treeSim_readout_zero Cat ws leg Dt X i s x k p
  | succ d ih =>
    intro j G Δ j' φ j'' l hD hφ hl hb hsp
    simp only [detTree, detRead, Option.map_eq_some_iff, Option.bind_eq_some_iff, Prod.mk.injEq] at hD
    obtain ⟨Δ', ⟨xz, hxz, Δin, hDin, rfl⟩, rfl, -⟩ := hD
    simp only [PlusCatalogue.treeMap, PlusCatalogue.readoutMap, Option.map_eq_some_iff, Option.bind_eq_some_iff,
      Prod.mk.injEq] at hφ
    obtain ⟨φ', ⟨xz', hxz', φin, hφin, rfl⟩, rfl, -⟩ := hφ
    rw [hxz] at hxz'
    cases hxz'
    simp only [RTree.items, Option.some.injEq] at hl
    subst hl
    obtain ⟨-, hx, hz⟩ := readoutSplit_lt hB hxz
    obtain ⟨hspell, hspin⟩ := hsp xz hxz
    have hin := ih xz.2 j (innerGaps (oflat Cat ws xz.1 true).length G) Δin (j + d + 1) φin (j + d + 1) [Item.node xz.2 false]
      (by simp [detTree, hDin]) (by simp [PlusCatalogue.treeMap, hφin]) rfl hz hspin
    have hc := hcore xz.1 false (wrapCuts (oflat Cat ws xz.1 true).length (oflat Cat ws xz.2 true).length G)
      [Item.node xz.2 false] φin Δin _ hx (hport (.readout x k xz.2 d) _ rfl hz) hin
    have hY₁ : Cat.ports ws (dualItems (crossItems xz.1 false [Item.node xz.2 false])) =
        [(Cat.flatAddr ws xz.1, true), (Cat.flatAddr ws xz.2, true), (Cat.flatAddr ws xz.1, false)] := by
      simp [crossItems, dualItems, Item.dual, PlusCatalogue.ports, PlusCatalogue.itemPorts]
    have hY₂ : Cat.ports ws (dualItems [Item.node p false]) = [(Cat.flatAddr ws p, true)] := by
      simp [dualItems, Item.dual, PlusCatalogue.ports, PlusCatalogue.itemPorts]
    rw [hY₁] at hc
    rw [hY₂]
    have hk' : (treeKeys Cat leg i s (.readout x k xz.2 d) j).1 = (treeKeys Cat leg i s (.readout x k p (d + 1)) j).1 :=
      rfl
    rw [hk'] at hc
    simp only [Bool.not_false] at hc
    have hK : plusVarCount (crossT Cat ws s xz.1 false φin) =
        (treeKeys Cat leg i s (.readout x k p (d + 1)) j).1.length := by
      have := plusVarCount_readoutMap Cat ws leg i s k d xz.2 j hφin
      simp only [crossT, plusVarCount, plusVarCount_crossRight, this]
      simp [treeKeys]
    exact denSim_bent_congr Cat ws Dt X s (hports p xz hxz hspell) (plusVarCount_bentFree Cat ws s _)
      (plusVarCount_bentFree Cat ws s _) hK hc

end SymPlGH.Paper.Section14Record
