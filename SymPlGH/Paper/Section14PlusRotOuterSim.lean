module

public import SymPlGH.Paper.Section14PlusRotDenShapes
public import SymPlGH.Paper.Section14PlusTextDiscKeysCount

/-!
# The expansion of the map of a rotated form and its regrouped disc (proof of Lemma 14.36, with Lemma 14.43)

The summed term at the unit of a composite or a tensor product of compressed expressions with keys depends on its arms
only through theirs (`denC_comp_congr`, `denC_tensor_congr`), when the keys of the first arm are as many as its
variables.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Record.RecordDatum
open scoped BigOperators

attribute [local instance] Classical.propDecidable

variable {n : ℕ} {S : CouponSignature n} {d : ℕ} (Dt : PTData S d) (X : CompressedExpansion S) (ws : WordProgram)

theorem denC_none {ρ : Dt.H} {c : CExpr S} {α : PlusVarKey → Option (Fin d)} {ks : List PlusVarKey}
    (h : CExpr.expandVars X ws c = none) : Dt.denC X ws ρ c α ks = none := by
  unfold PTData.denC
  rw [h]

theorem denC_eq_none_iff {ρ : Dt.H} {c : CExpr S} {α : PlusVarKey → Option (Fin d)} {ks : List PlusVarKey} :
    Dt.denC X ws ρ c α ks = none ↔ CExpr.expandVars X ws c = none := by
  unfold PTData.denC
  rcases h : CExpr.expandVars X ws c with _ | ⟨⟨u, v, e⟩, ps⟩ <;> simp

/-- **A composite depends on its arms through their summed terms** (with their words), the keys of the first arm as many
as its variables. -/
theorem denC_comp_congr (ρ : Dt.H) (α : PlusVarKey → Option (Fin d)) {f g f' g' : CExpr S}
    {kf kg kf' kg' : List PlusVarKey} (hlf : kf.length = plusVarCount f) (hlf' : kf'.length = plusVarCount f')
    (hf : Dt.denC X ws ρ f α kf = Dt.denC X ws ρ f' α kf') (hg : Dt.denC X ws ρ g α kg = Dt.denC X ws ρ g' α kg') :
    Dt.denC X ws ρ (.comp f g) α (kf ++ kg) = Dt.denC X ws ρ (.comp f' g') α (kf' ++ kg') := by
  rcases ef : CExpr.expandVars X ws f with _ | ⟨⟨u, v, e₁⟩, p₁⟩
  · have ef' : CExpr.expandVars X ws f' = none := by
      rw [← denC_eq_none_iff Dt X ws (ρ := ρ) (α := α) (ks := kf'), ← hf, denC_none Dt X ws ef]
    rw [denC_none Dt X ws (by simp [CExpr.expandVars, ef]), denC_none Dt X ws (by simp [CExpr.expandVars, ef'])]
  rcases ef' : CExpr.expandVars X ws f' with _ | ⟨⟨u', v', e₁'⟩, p₁'⟩
  · rw [denC_of_expand Dt X ws ef, denC_none Dt X ws ef'] at hf; cases hf
  rcases eg : CExpr.expandVars X ws g with _ | ⟨⟨v₂, w, e₂⟩, p₂⟩
  · have eg' : CExpr.expandVars X ws g' = none := by
      rw [← denC_eq_none_iff Dt X ws (ρ := ρ) (α := α) (ks := kg'), ← hg, denC_none Dt X ws eg]
    rw [denC_none Dt X ws (by simp [CExpr.expandVars, ef, eg]),
      denC_none Dt X ws (by simp [CExpr.expandVars, ef', eg'])]
  rcases eg' : CExpr.expandVars X ws g' with _ | ⟨⟨v₂', w', e₂'⟩, p₂'⟩
  · rw [denC_of_expand Dt X ws eg, denC_none Dt X ws eg'] at hg; cases hg
  rw [denC_of_expand Dt X ws ef, denC_of_expand Dt X ws ef', Option.some.injEq] at hf
  rw [denC_of_expand Dt X ws eg, denC_of_expand Dt X ws eg', Option.some.injEq] at hg
  obtain ⟨rfl, rfl, hf⟩ := denMat_eq Dt hf
  obtain ⟨rfl, rfl, hg⟩ := denMat_eq Dt hg
  by_cases hv : v₂ = v
  · subst hv
    have l1 : kf.length = p₁.length := by rw [hlf, plusVarCount_expandVars X ws f ef]
    have l1' : kf'.length = p₁'.length := by rw [hlf', plusVarCount_expandVars X ws f' ef']
    rw [denC_comp Dt X ws ρ α ef eg l1, denC_comp Dt X ws ρ α ef' eg' l1', eq_of_heq hf, eq_of_heq hg]
  · have h1 : CExpr.expandVars X ws (.comp f g) = none := by
      simp [CExpr.expandVars, ef, eg, hv]
    have h2 : CExpr.expandVars X ws (.comp f' g') = none := by
      simp [CExpr.expandVars, ef', eg', hv]
    rw [denC_none Dt X ws h1, denC_none Dt X ws h2]

/-- **A tensor product depends on its arms through their summed terms** (with their words) at every lift, the keys of
the first arm as many as its variables. -/
theorem denC_tensor_congr (ρ : Dt.H) (α : PlusVarKey → Option (Fin d)) {f g f' g' : CExpr S}
    {kf kg kf' kg' : List PlusVarKey} (hlf : kf.length = plusVarCount f) (hlf' : kf'.length = plusVarCount f')
    (hf : ∀ ρ', Dt.denC X ws ρ' f α kf = Dt.denC X ws ρ' f' α kf')
    (hg : Dt.denC X ws ρ g α kg = Dt.denC X ws ρ g' α kg') :
    Dt.denC X ws ρ (.tensor f g) α (kf ++ kg) = Dt.denC X ws ρ (.tensor f' g') α (kf' ++ kg') := by
  rcases ef : CExpr.expandVars X ws f with _ | ⟨⟨u, v, e₁⟩, p₁⟩
  · have ef' : CExpr.expandVars X ws f' = none := by
      rw [← denC_eq_none_iff Dt X ws (ρ := ρ) (α := α) (ks := kf'), ← hf, denC_none Dt X ws ef]
    rw [denC_none Dt X ws (by simp [CExpr.expandVars, ef]), denC_none Dt X ws (by simp [CExpr.expandVars, ef'])]
  rcases ef' : CExpr.expandVars X ws f' with _ | ⟨⟨u', v', e₁'⟩, p₁'⟩
  · have := hf ρ
    rw [denC_of_expand Dt X ws ef, denC_none Dt X ws ef'] at this; cases this
  rcases eg : CExpr.expandVars X ws g with _ | ⟨⟨u₂, v₂, e₂⟩, p₂⟩
  · have eg' : CExpr.expandVars X ws g' = none := by
      rw [← denC_eq_none_iff Dt X ws (ρ := ρ) (α := α) (ks := kg'), ← hg, denC_none Dt X ws eg]
    rw [denC_none Dt X ws (by simp [CExpr.expandVars, ef, eg]),
      denC_none Dt X ws (by simp [CExpr.expandVars, ef', eg'])]
  rcases eg' : CExpr.expandVars X ws g' with _ | ⟨⟨u₂', v₂', e₂'⟩, p₂'⟩
  · rw [denC_of_expand Dt X ws eg, denC_none Dt X ws eg'] at hg; cases hg
  rw [denC_of_expand Dt X ws eg, denC_of_expand Dt X ws eg', Option.some.injEq] at hg
  obtain ⟨rfl, rfl, hg⟩ := denMat_eq Dt hg
  have hf' := hf (letI := Dt.grp; leftLift Dt.σ v₂ ρ)
  rw [denC_of_expand Dt X ws ef, denC_of_expand Dt X ws ef', Option.some.injEq] at hf'
  obtain ⟨rfl, rfl, hf'⟩ := denMat_eq Dt hf'
  have l1 : kf.length = p₁.length := by rw [hlf, plusVarCount_expandVars X ws f ef]
  have l1' : kf'.length = p₁'.length := by rw [hlf', plusVarCount_expandVars X ws f' ef']
  rw [denC_tensor Dt X ws ρ α ef eg l1, denC_tensor Dt X ws ρ α ef' eg' l1', eq_of_heq hf', eq_of_heq hg]

/-! ## The outer layer of the map of a rotated form -/

section Outer

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram)

/-- **The outer layer of the map of a rotated form** (as in `PlusCatalogue.nodePlus`): the cup of the ports `Qp` beside
the ports `S₁`, the sides `G` beside the ports `Pp`, the map `x` between `Qp` and `Pp`, the pairing of `Pp` beside the
ports `S₂`. -/
def rotOuterE (S₁ Qp Pp S₂ : List (ℕ × Bool)) (G x : CExpr P.R.signature) : CExpr P.R.signature :=
  .comp (.tensor (Cat.idPorts ws S₁) (Cat.cupPorts ws Qp))
    (.comp (.tensor G (Cat.idPorts ws Pp))
      (.comp (.tensor (Cat.idPorts ws Qp) (.tensor x (Cat.idPorts ws Pp)))
        (.tensor (Cat.capPorts ws Pp) (Cat.idPorts ws S₂))))

variable {d : ℕ} (Dt : PTData P.R.signature d) (X : CompressedExpansion P.R.signature)

/-- **The outer layer depends on the sides and the map through their summed terms**, their keys as many as their
variables. -/
theorem denC_rotOuter_congr (S₁ Qp Pp S₂ : List (ℕ × Bool)) {G G' x x' : CExpr P.R.signature}
    (α : PlusVarKey → Option (Fin d)) {kG kG' kx kx' : List PlusVarKey}
    (hlG : kG.length = plusVarCount G) (hlG' : kG'.length = plusVarCount G')
    (hlx : kx.length = plusVarCount x) (hlx' : kx'.length = plusVarCount x')
    (hG : ∀ ρ, Dt.denC X (Cat.plusProgram ws) ρ G α kG = Dt.denC X (Cat.plusProgram ws) ρ G' α kG')
    (hx : ∀ ρ, Dt.denC X (Cat.plusProgram ws) ρ x α kx = Dt.denC X (Cat.plusProgram ws) ρ x' α kx') (ρ : Dt.H) :
    Dt.denC X (Cat.plusProgram ws) ρ (rotOuterE Cat ws S₁ Qp Pp S₂ G x) α (kG ++ kx) =
      Dt.denC X (Cat.plusProgram ws) ρ (rotOuterE Cat ws S₁ Qp Pp S₂ G' x') α (kG' ++ kx') := by
  have e : ∀ a b : List PlusVarKey, a ++ b = [] ++ ((a ++ []) ++ (([] ++ (b ++ [])) ++ [])) := by intro a b; simp
  rw [e kG kx, e kG' kx']
  unfold rotOuterE
  have z1 : ([] : List PlusVarKey).length =
      plusVarCount (CExpr.tensor (Cat.idPorts ws S₁) (Cat.cupPorts ws Qp)) := by
    simp [plusVarCount, plusVarCount_idPorts, plusVarCount_cupPorts]
  refine denC_comp_congr Dt X _ ρ α z1 z1 rfl ?_
  have l2 : (kG ++ []).length = plusVarCount (CExpr.tensor G (Cat.idPorts ws Pp)) := by
    simp [plusVarCount, plusVarCount_idPorts, hlG]
  have l2' : (kG' ++ []).length = plusVarCount (CExpr.tensor G' (Cat.idPorts ws Pp)) := by
    simp [plusVarCount, plusVarCount_idPorts, hlG']
  refine denC_comp_congr Dt X _ ρ α l2 l2' ?_ ?_
  · exact denC_tensor_congr Dt X _ ρ α hlG hlG' hG rfl
  have l3 : ([] ++ (kx ++ [])).length =
      plusVarCount (CExpr.tensor (Cat.idPorts ws Qp) (.tensor x (Cat.idPorts ws Pp))) := by
    simp [plusVarCount, plusVarCount_idPorts, hlx]
  have l3' : ([] ++ (kx' ++ [])).length =
      plusVarCount (CExpr.tensor (Cat.idPorts ws Qp) (.tensor x' (Cat.idPorts ws Pp))) := by
    simp [plusVarCount, plusVarCount_idPorts, hlx']
  refine denC_comp_congr Dt X _ ρ α l3 l3' ?_ rfl
  have z0 : ([] : List PlusVarKey).length = plusVarCount (Cat.idPorts ws Qp) := by simp [plusVarCount_idPorts]
  exact denC_tensor_congr Dt X _ ρ α z0 z0 (fun _ => rfl)
    (denC_tensor_congr Dt X _ ρ α hlx hlx' hx rfl)

end Outer

/-! ## The sides -/

section Sides

open SymPlGH.Paper.Section14Composite SymPlGH.NativeOwner

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram) (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature)
  {d : ℕ} (Dt : PTData P.R.signature d)

/-- **A side of the expansion and the side of the regrouped disc agree**: at a map `β` by the side equation `hβ` (the
chain of the side), at an identity side with no wires by the identity of the ports, and otherwise by `hedge`. -/
theorem rotSide_denC {dimE : ℕ → ℕ} (F : KitAtTransFold Cat dimE) (K : RecordKit) (jA jI : Bool → ℕ → ℕ)
    {i : ℕ} {isR : Bool} {c₁ cS cT : List Item} {o : Option (RotSide P)} {ss : List (Option (RotSide P))}
    {x : CExpr P.R.signature} {xk : List PlusVarKey} (α : PlusVarKey → Option (Fin d))
    (hspec : SideSpec Cat ws leg K i (if isR then 0 else 1) (if isR then 3 else 2)
      (WordNode.dualWord (Cat.pws ws (Cat.ports ws c₁))) (itemsWord ws cS) (itemsWord ws cT) o)
    (hwires : ∀ sp, o = some sp → ∃ a b, cS = [.wire a] ∧ cT = [.wire b])
    (hβ : ∀ sp N M, o = some sp → sp.incl.src = [(N, true)] → sp.adj.tgt = [(M, true)] → ∀ ρ,
      Dt.denC P.X (Cat.plusProgram ws) ρ
          (bendE Cat ws (dualPorts (Cat.ports ws c₁)) N M (Cat.transF ws (dualPorts (Cat.ports ws c₁)) M)) α
          (transFKeys i isR 0 (dualPorts (Cat.ports ws c₁)).length) =
        Dt.denC P.X (Cat.plusProgram ws) ρ (rotChainE Cat ws sp.side sp.incl ss sp.adj (rotPorts Cat ws c₁)) α
          (rotChainKeys leg i isR (Cat.ports ws c₁).length (rotPorts Cat ws c₁).length jA jI (some sp)))
    (hedge : o = none → ¬ (cS = [] ∧ cT = []) → ∀ ρ, Dt.denC P.X (Cat.plusProgram ws) ρ x α xk =
      Dt.denC P.X (Cat.plusProgram ws) ρ (Cat.idPorts ws (dualPorts (Cat.ports ws c₁))) α []) (ρ : Dt.H) :
    Dt.denC P.X (Cat.plusProgram ws) ρ (Cat.sideE ws (dualPorts (Cat.ports ws c₁)) true cS cT x) α
        (sideKeys Cat ws i isR (dualPorts (Cat.ports ws c₁)) true cS cT xk) =
      Dt.denC P.X (Cat.plusProgram ws) ρ (rotSideRegrouped Cat ws c₁ o ss) α
        (rotChainKeys leg i isR (Cat.ports ws c₁).length (rotPorts Cat ws c₁).length jA jI o) := by
  cases o with
  | none =>
    obtain ⟨hS, hT⟩ := hspec
    have nw : ∀ a, cS ≠ [.wire a] := fun a h => by simp [h, itemsWord, Item.word] at hS
    by_cases h0 : cS = [] ∧ cT = []
    · obtain ⟨rfl, rfl⟩ := h0
      rfl
    · have eS : Cat.sideE ws (dualPorts (Cat.ports ws c₁)) true cS cT x = x := by
        unfold PlusCatalogue.sideE PlusCatalogue.sideCore
        simp only [if_true]
        split
        · exact absurd ⟨rfl, rfl⟩ h0
        · exact absurd rfl (nw _)
        · rfl
      have eK : sideKeys Cat ws i isR (dualPorts (Cat.ports ws c₁)) true cS cT xk = xk := by
        unfold sideKeys
        simp only [if_true]
        split
        · exact absurd ⟨rfl, rfl⟩ h0
        · exact absurd rfl (nw _)
        · rfl
      rw [eS, eK]
      exact hedge rfl h0 ρ
  | some sp =>
    obtain ⟨a, b, rfl, rfl⟩ := hwires sp rfl
    obtain ⟨a', b', N, x₀, y₀, hS, hT, -, -, hwa, hbk, hrt, hwb, hx, hy, rfl⟩ := hspec
    simp only [itemsWord, List.flatMap_cons, List.flatMap_nil, List.append_nil, Item.word, List.cons.injEq,
      and_true] at hS hT
    subst hS hT
    set D := dualPorts (Cat.ports ws c₁) with hD
    have hpw : Cat.portsWord ws D = WordNode.dualWord (Cat.pws ws (Cat.ports ws c₁)) := by
      rw [show Cat.portsWord ws D = Cat.pws ws D from rfl, hD, pws_dualPorts]
    have hinc : (Cat.inclusion (Cat.side a) a).isSome := by
      unfold PlusCatalogue.occAt at hx
      cases h : Cat.inclusion (Cat.side a) a with
      | none => rw [h] at hx; cases hx
      | some _ => rfl
    have hcond : (Cat.inclusion (Cat.side a) a).isSome ∧
        Cat.bank (Cat.trW (WordNode.dualWord (Cat.portsWord ws D)) N) ∧
        Cat.trF ws D (Cat.trW (WordNode.dualWord (Cat.portsWord ws D)) N) = N ∧
        Cat.wl b = [(Cat.trW (WordNode.dualWord (Cat.portsWord ws D)) N, true)] := by
      rw [hpw]
      refine ⟨hinc, hbk, ?_, hwb⟩
      rw [trF_eq F, hD, pws_dualPorts]
      exact hrt
    have eS : Cat.sideE ws D true [.wire a] [.wire b] x =
        bendE Cat ws D N (Cat.trW (WordNode.dualWord (Cat.portsWord ws D)) N)
          (Cat.transF ws D (Cat.trW (WordNode.dualWord (Cat.portsWord ws D)) N)) := by
      simp only [PlusCatalogue.sideE, if_true, PlusCatalogue.sideCore, hwa, if_pos hcond]
      rfl
    have eK : sideKeys Cat ws i isR D true [.wire a] [.wire b] xk = transFKeys i isR 0 D.length := by
      simp only [sideKeys, if_true, hwa, if_pos hcond]
    rw [eS, eK]
    rw [hpw]
    exact hβ _ N _ rfl hwa hwb ρ

end Sides

/-! ## The expansion of the node -/

section Node

open SymPlGH.Paper.Section14Composite SymPlGH.NativeOwner

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram) (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature)

/-- **The expansion of the map of a rotated form is its outer layer** round the two sides and the map. -/
theorem nodePlus_rotMap_eq {K : RecordKit} {legs : ℕ → Option (List Item × List Item)}
    {env : ℕ → Option (CExpr P.R.signature)} {i tR tL j k : ℕ} {x : CExpr P.R.signature}
    (h : Cat.nodePlus ws leg K legs env i (.rotMap tR tL j k) = some x) :
    ∃ xR xL xJ lR lL lJ cJ cR cL cLt cRt, env tR = some xR ∧ env tL = some xL ∧ env j = some xJ ∧
      legs tR = some lR ∧ legs tL = some lL ∧ legs j = some lJ ∧ splitItems ws k lJ.2 = some cJ ∧
      splitItems ws ((itemsWord ws lR.1).length - k) lR.1 = some cR ∧
      splitItems ws ((itemsWord ws lL.1).length - k) lL.1 = some cL ∧ splitItems ws k lL.2 = some cLt ∧
      splitItems ws k lR.2 = some cRt ∧
      x = rotOuterE Cat ws (Cat.ports ws (cR.1 ++ cL.1)) (dualPorts (Cat.ports ws cJ.1)) (Cat.ports ws cJ.1)
        (Cat.ports ws cJ.2 ++ Cat.ports ws cJ.1)
        (CExpr.comp (.tensor (Cat.idPorts ws (Cat.ports ws cR.1))
            (Cat.sideE ws (dualPorts (Cat.ports ws cJ.1)) (cJ.1.all (itemIsNode ws)) cL.1 cLt.2 xL))
          (.tensor (Cat.sideE ws (dualPorts (Cat.ports ws cJ.1)) (cJ.1.all (itemIsNode ws)) cR.1 cRt.2 xR)
            (Cat.idPorts ws (Cat.ports ws cLt.2)))) xJ := by
  simp only [PlusCatalogue.nodePlus, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
  obtain ⟨xR, hxR, xL, hxL, xJ, hxJ, lR, hlR, lL, hlL, lJ, hlJ, cJ, hcJ, cR, hcR, cL, hc_l, cLt, hcLt, cRt, hcRt,
    rfl⟩ := h
  exact ⟨xR, xL, xJ, lR, lL, lJ, cJ, cR, cL, cLt, cRt, hxR, hxL, hxJ, hlR, hlL, hlJ, hcJ, hcR, hc_l, hcLt, hcRt, rfl⟩

/-- **The keys of the expansion of the map of a rotated form**: the left side, the right side, the map. -/
theorem rotTextKeys_eq {legs : ℕ → Option (List Item × List Item)} {i tR tL j k : ℕ} (envK : ℕ → List PlusVarKey)
    {lR lL lJ cJ cR cL cLt cRt : List Item × List Item} (hlR : legs tR = some lR) (hlL : legs tL = some lL)
    (hlJ : legs j = some lJ) (hcJ : splitItems ws k lJ.2 = some cJ)
    (hcR : splitItems ws ((itemsWord ws lR.1).length - k) lR.1 = some cR)
    (hc_l : splitItems ws ((itemsWord ws lL.1).length - k) lL.1 = some cL) (hcLt : splitItems ws k lL.2 = some cLt)
    (hcRt : splitItems ws k lR.2 = some cRt) :
    rotTextKeys Cat ws legs i tR tL j k envK =
      sideKeys Cat ws i false (dualPorts (Cat.ports ws cJ.1)) (cJ.1.all (itemIsNode ws)) cL.1 cLt.2 (envK tL) ++
        sideKeys Cat ws i true (dualPorts (Cat.ports ws cJ.1)) (cJ.1.all (itemIsNode ws)) cR.1 cRt.2 (envK tR) ++
        envK j := by
  simp only [rotTextKeys, hlR, hlL, hlJ, hcJ, hcR, hc_l, hcLt, hcRt]

end Node

/-! ## A vanishing map makes the outer layer vanish -/

section Zero

variable {n : ℕ} {S : CouponSignature n} {d : ℕ} (Dt : PTData S d) (X : CompressedExpansion S) (ws : WordProgram)

theorem denTensor_zero_left_rot {𝕜 : Type} [CommRing 𝕜] {Λ : Type} [Fintype Λ] [DecidableEq Λ]
    {Y V Y' V' : Type} [Fintype Y] [DecidableEq Y] [Fintype V] [DecidableEq V] [Fintype Y'] [DecidableEq Y']
    [Fintype V'] [DecidableEq V'] (PF PB : RefPassage Λ Y 𝕜) (x : Matrix (Λ × V') (Λ × Y') 𝕜) :
    denTensor PF PB (0 : Matrix (Λ × V) (Λ × Y) 𝕜) x = 0 := by
  ext p q
  simp [denTensor]

theorem denTensor_zero_right_rot {𝕜 : Type} [CommRing 𝕜] {Λ : Type} [Fintype Λ] [DecidableEq Λ]
    {Y V Y' V' : Type} [Fintype Y] [DecidableEq Y] [Fintype V] [DecidableEq V] [Fintype Y'] [DecidableEq Y']
    [Fintype V'] [DecidableEq V'] (PF PB : RefPassage Λ Y 𝕜) (z : Matrix (Λ × V) (Λ × Y) 𝕜) :
    denTensor PF PB z (0 : Matrix (Λ × V') (Λ × Y') 𝕜) = 0 := by
  ext p q
  simp [denTensor]

/-- The arms of an expanded composite expand, between matching words. -/
theorem expandVars_comp_some {f g : CExpr S} {E : Σ u v, OExpr S u v} {ps : List ℕ}
    (h : CExpr.expandVars X ws (.comp f g) = some (E, ps)) :
    ∃ u v w ef eg pf pg, CExpr.expandVars X ws f = some (⟨u, v, ef⟩, pf) ∧
      CExpr.expandVars X ws g = some (⟨v, w, eg⟩, pg) := by
  simp only [CExpr.expandVars] at h
  split at h
  · rename_i u v e pf v' w e' pg hf hg
    split_ifs at h with hv
    subst hv
    exact ⟨u, v', w, e, e', pf, pg, hf, hg⟩
  · cases h

/-- The arms of an expanded tensor product expand. -/
theorem expandVars_tensor_some {f g : CExpr S} {E : Σ u v, OExpr S u v} {ps : List ℕ}
    (h : CExpr.expandVars X ws (.tensor f g) = some (E, ps)) :
    ∃ u v u' v' ef eg pf pg, CExpr.expandVars X ws f = some (⟨u, v, ef⟩, pf) ∧
      CExpr.expandVars X ws g = some (⟨u', v', eg⟩, pg) := by
  simp only [CExpr.expandVars] at h
  split at h
  · rename_i u v e pf u' v' e' pg hf hg
    exact ⟨u, v, u', v', e, e', pf, pg, hf, hg⟩
  · cases h

/-- **Where the second arm of a composite vanishes at the lift, so does the composite.** -/
theorem denC_comp_zero_right (ρ : Dt.H) (α : PlusVarKey → Option (Fin d)) {f g : CExpr S} {kf kg : List PlusVarKey}
    (hlf : kf.length = plusVarCount f)
    (hg : ∀ m : DenMat Dt, Dt.denC X ws ρ g α kg = some m → m.2.2 = 0) :
    ∀ m : DenMat Dt, Dt.denC X ws ρ (.comp f g) α (kf ++ kg) = some m → m.2.2 = 0 := by
  intro m hm
  rcases he : CExpr.expandVars X ws (.comp f g) with _ | ⟨E, ps⟩
  · rw [denC_none Dt X ws he] at hm; cases hm
  obtain ⟨u, v, w, ef, eg, pf, pg, hf', hg'⟩ := expandVars_comp_some X ws he
  have l1 : kf.length = pf.length := by rw [hlf, plusVarCount_expandVars X ws f hf']
  rw [denC_comp Dt X ws ρ α hf' hg' l1, Option.some.injEq] at hm
  subst hm
  have := hg _ (denC_of_expand Dt X ws hg')
  simp only at this ⊢
  rw [this, Matrix.zero_mul]

/-- **Where the first arm of a composite vanishes at the lift, so does the composite.** -/
theorem denC_comp_zero_left (ρ : Dt.H) (α : PlusVarKey → Option (Fin d)) {f g : CExpr S} {kf kg : List PlusVarKey}
    (hlf : kf.length = plusVarCount f)
    (hf : ∀ m : DenMat Dt, Dt.denC X ws ρ f α kf = some m → m.2.2 = 0) :
    ∀ m : DenMat Dt, Dt.denC X ws ρ (.comp f g) α (kf ++ kg) = some m → m.2.2 = 0 := by
  intro m hm
  rcases he : CExpr.expandVars X ws (.comp f g) with _ | ⟨E, ps⟩
  · rw [denC_none Dt X ws he] at hm; cases hm
  obtain ⟨u, v, w, ef, eg, pf, pg, hf', hg'⟩ := expandVars_comp_some X ws he
  have l1 : kf.length = pf.length := by rw [hlf, plusVarCount_expandVars X ws f hf']
  rw [denC_comp Dt X ws ρ α hf' hg' l1, Option.some.injEq] at hm
  subst hm
  have := hf _ (denC_of_expand Dt X ws hf')
  simp only at this ⊢
  rw [this, Matrix.mul_zero]

/-- **Where the second arm of a tensor product vanishes at the lift, so does the tensor product.** -/
theorem denC_tensor_zero_right (ρ : Dt.H) (α : PlusVarKey → Option (Fin d)) {f g : CExpr S} {kf kg : List PlusVarKey}
    (hlf : kf.length = plusVarCount f)
    (hg : ∀ m : DenMat Dt, Dt.denC X ws ρ g α kg = some m → m.2.2 = 0) :
    ∀ m : DenMat Dt, Dt.denC X ws ρ (.tensor f g) α (kf ++ kg) = some m → m.2.2 = 0 := by
  intro m hm
  rcases he : CExpr.expandVars X ws (.tensor f g) with _ | ⟨E, ps⟩
  · rw [denC_none Dt X ws he] at hm; cases hm
  obtain ⟨u, v, u', v', ef, eg, pf, pg, hf', hg'⟩ := expandVars_tensor_some X ws he
  have l1 : kf.length = pf.length := by rw [hlf, plusVarCount_expandVars X ws f hf']
  rw [denC_tensor Dt X ws ρ α hf' hg' l1, Option.some.injEq] at hm
  subst hm
  have := hg _ (denC_of_expand Dt X ws hg')
  simp only at this ⊢
  rw [this, denTensor_zero_right_rot]
  rfl

/-- **Where the first arm of a tensor product vanishes at the left lift past the output word of the second, so does
the tensor product.** -/
theorem denC_tensor_zero_left (ρ : Dt.H) (α : PlusVarKey → Option (Fin d)) {f g : CExpr S} {kf kg : List PlusVarKey}
    (hlf : kf.length = plusVarCount f)
    (hf : ∀ ρ' (m : DenMat Dt), Dt.denC X ws ρ' f α kf = some m → m.2.2 = 0) :
    ∀ m : DenMat Dt, Dt.denC X ws ρ (.tensor f g) α (kf ++ kg) = some m → m.2.2 = 0 := by
  intro m hm
  rcases he : CExpr.expandVars X ws (.tensor f g) with _ | ⟨E, ps⟩
  · rw [denC_none Dt X ws he] at hm; cases hm
  obtain ⟨u, v, u', v', ef, eg, pf, pg, hf', hg'⟩ := expandVars_tensor_some X ws he
  have l1 : kf.length = pf.length := by rw [hlf, plusVarCount_expandVars X ws f hf']
  rw [denC_tensor Dt X ws ρ α hf' hg' l1, Option.some.injEq] at hm
  subst hm
  have := hf (letI := Dt.grp; leftLift Dt.σ v' ρ) _ (denC_of_expand Dt X ws (ρ := letI := Dt.grp; leftLift Dt.σ v' ρ)
    (α := α) (ks := kf) hf')
  simp only at this ⊢
  rw [this, denTensor_zero_left_rot]
  rfl

end Zero

section OuterZero

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram) {d : ℕ} (Dt : PTData P.R.signature d)
  (X : CompressedExpansion P.R.signature)

/-- **Where the map vanishes at every lift, so does the outer layer.** -/
theorem denC_rotOuter_zero (S₁ Qp Pp S₂ : List (ℕ × Bool)) {G x : CExpr P.R.signature}
    (α : PlusVarKey → Option (Fin d)) {kG kx : List PlusVarKey} (hlG : kG.length = plusVarCount G)
    (hlx : kx.length = plusVarCount x)
    (hx : ∀ ρ' (m : DenMat Dt), Dt.denC X (Cat.plusProgram ws) ρ' x α kx = some m → m.2.2 = 0) (ρ : Dt.H) :
    ∀ m : DenMat Dt, Dt.denC X (Cat.plusProgram ws) ρ (rotOuterE Cat ws S₁ Qp Pp S₂ G x) α (kG ++ kx) = some m →
      m.2.2 = 0 := by
  have e : kG ++ kx = [] ++ ((kG ++ []) ++ (([] ++ (kx ++ [])) ++ [])) := by simp
  rw [e]
  unfold rotOuterE
  have z1 : ([] : List PlusVarKey).length =
      plusVarCount (CExpr.tensor (Cat.idPorts ws S₁) (Cat.cupPorts ws Qp)) := by
    simp [plusVarCount, plusVarCount_idPorts, plusVarCount_cupPorts]
  refine denC_comp_zero_right Dt X _ ρ α z1 ?_
  have l2 : (kG ++ []).length = plusVarCount (CExpr.tensor G (Cat.idPorts ws Pp)) := by
    simp [plusVarCount, plusVarCount_idPorts, hlG]
  refine denC_comp_zero_right Dt X _ ρ α l2 ?_
  have l3 : ([] ++ (kx ++ [])).length =
      plusVarCount (CExpr.tensor (Cat.idPorts ws Qp) (.tensor x (Cat.idPorts ws Pp))) := by
    simp [plusVarCount, plusVarCount_idPorts, hlx]
  refine denC_comp_zero_left Dt X _ ρ α l3 ?_
  have z0 : ([] : List PlusVarKey).length = plusVarCount (Cat.idPorts ws Qp) := by simp [plusVarCount_idPorts]
  refine denC_tensor_zero_right Dt X _ ρ α z0 ?_
  exact denC_tensor_zero_left Dt X _ ρ α hlx hx

end OuterZero

/-! ## The simulation at the map of a rotated form -/

section Assembly

open SymPlGH.Paper.Section14Composite SymPlGH.NativeOwner

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram) {d : ℕ} (Dt : PTData P.R.signature d)

theorem denMat_mk_eq {u v u' v' : List (Fin P.R.letters)}
    {m : Matrix (Dt.R.Reg × SymPlGH.Evaluation.Odd.Record.WordIdx Dt.dim v)
      (Dt.R.Reg × SymPlGH.Evaluation.Odd.Record.WordIdx Dt.dim u) Dt.L.K}
    {m' : Matrix (Dt.R.Reg × SymPlGH.Evaluation.Odd.Record.WordIdx Dt.dim v')
      (Dt.R.Reg × SymPlGH.Evaluation.Odd.Record.WordIdx Dt.dim u') Dt.L.K}
    (hu : u = u') (hv : v = v') (h : HEq m m') : (⟨u, v, m⟩ : DenMat Dt) = ⟨u', v', m'⟩ := by
  subst hu hv
  cases h
  rfl

/-- **The data of a side of the map of a rotated form for the simulation**, at the position `isR` with the items `c₁` of
the ports, the items `cS`, `cT` of its wires, its part `o` in the disc and its seams `ss`, and its expression `x` in
the expansion with the keys `xk`: the keys of the side of the expansion and of the chain of the side are as many as
their variables; a map `β` has single wires and its side equation (the chain of the side, `RotSideChain`) at the
valuations of `A`; an identity side with wires other than none has the expression `x` agreeing with the identity of
the ports. -/
def RotSideOK (A : Set (PlusVarKey → Option (Fin d))) (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature)
    (jA jI : Bool → ℕ → ℕ) (i : ℕ) (isR : Bool) (c₁ cS cT : List Item) (o : Option (RotSide P))
    (ss : List (Option (RotSide P))) (x : CExpr P.R.signature) (xk : List PlusVarKey) : Prop :=
  (sideKeys Cat ws i isR (dualPorts (Cat.ports ws c₁)) true cS cT xk).length =
      plusVarCount (Cat.sideE ws (dualPorts (Cat.ports ws c₁)) true cS cT x) ∧
    (rotChainKeys leg i isR (Cat.ports ws c₁).length (rotPorts Cat ws c₁).length jA jI o).length =
      plusVarCount (rotSideRegrouped Cat ws c₁ o ss) ∧
    (∀ sp, o = some sp → ∃ a b, cS = [.wire a] ∧ cT = [.wire b]) ∧
    (∀ sp N M, o = some sp → sp.incl.src = [(N, true)] → sp.adj.tgt = [(M, true)] → ∀ ρ, ∀ α ∈ A,
      Dt.denC P.X (Cat.plusProgram ws) ρ
          (bendE Cat ws (dualPorts (Cat.ports ws c₁)) N M (Cat.transF ws (dualPorts (Cat.ports ws c₁)) M)) α
          (transFKeys i isR 0 (dualPorts (Cat.ports ws c₁)).length) =
        Dt.denC P.X (Cat.plusProgram ws) ρ (rotChainE Cat ws sp.side sp.incl ss sp.adj (rotPorts Cat ws c₁)) α
          (rotChainKeys leg i isR (Cat.ports ws c₁).length (rotPorts Cat ws c₁).length jA jI (some sp))) ∧
    (o = none → ¬ (cS = [] ∧ cT = []) → ∀ ρ, ∀ α ∈ A, Dt.denC P.X (Cat.plusProgram ws) ρ x α xk =
      Dt.denC P.X (Cat.plusProgram ws) ρ (Cat.idPorts ws (dualPorts (Cat.ports ws c₁))) α [])

/-- **The expansion of the map of a rotated form and its disc with the seams simulate each other** (Lemma 14.36, with
Lemma 14.43): where the expansion of the node is `x` and its disc is `Δ'`, with the disc `dJ` of the map keyed by `dk`,
when the map and its disc simulate each other, the disc with the seams agrees with its regrouping (`RotRegroup`), the
two sides satisfy `RotSideOK`, and the valuations of `A` agreeing with a valuation on the keys of the disc of the map
give one agreeing with it on all the keys of the disc, wherever the summed term of the disc does not vanish. -/
theorem rotMap_ptSim (A : Set (PlusVarKey → Option (Fin d))) {dimE : ℕ → ℕ} (F : KitAtTransFold Cat dimE)
    (K : RecordKit) (legs : ℕ → Option (List Item × List Item)) (cands : Bool → List Letter)
    (legT legD : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature) (jA jI : Bool → ℕ → ℕ) {i tR tL j k : ℕ}
    {env : ℕ → Option (CExpr P.R.signature)} {envK : ℕ → List PlusVarKey} {dJ : Disc Letter (Section14Composite.Piece P)}
    {dk : List PlusVarKey} {x : CExpr P.R.signature} {Δ' : Disc Letter (Section14Composite.Piece P)}
    (hx : Cat.nodePlus ws legT K legs env i (.rotMap tR tL j k) = some x)
    (hΔ : rotMapDisc' Cat ws legD cands K legs (some dJ) i tR tL j k = some Δ')
    (hJ : ∀ xJ, env j = some xJ →
      PTSim Dt P.X (Cat.plusProgram ws) A xJ (envK j) (flatten Cat ws (dJ.term (plusKinds Cat ws))) dk)
    (hlJ : ∀ xJ, env j = some xJ → (envK j).length = plusVarCount xJ)
    (hldk : dk.length = plusVarCount (flatten Cat ws (dJ.term (plusKinds Cat ws))))
    (hRG : ∀ c, rotMapRegrouped Cat ws legD cands K legs (some dJ) i tR tL j k = some c → ∀ ρ α,
      Dt.denC P.X (Cat.plusProgram ws) ρ (flatten Cat ws (Δ'.term (plusKinds Cat ws))) α
          (rotDiscKeysS Cat ws legD K legs jA jI i tR tL j k dk) =
        Dt.denC P.X (Cat.plusProgram ws) ρ c α (rotRegroupedKeys Cat ws legD K legs jA jI i tR tL j k dk))
    (hsides : ∀ lR lL lJ cJ cR cL cLt cRt oR oL ss xR xL, legs tR = some lR → legs tL = some lL →
      legs j = some lJ → splitItems ws k lJ.2 = some cJ →
      splitItems ws ((itemsWord ws lR.1).length - k) lR.1 = some cR →
      splitItems ws ((itemsWord ws lL.1).length - k) lL.1 = some cL → splitItems ws k lL.2 = some cLt →
      splitItems ws k lR.2 = some cRt → cJ.1.all (itemIsNode ws) = true →
      SideSpec Cat ws legD K i 0 3 (WordNode.dualWord (Cat.pws ws (Cat.ports ws cJ.1))) (itemsWord ws cR.1)
        (itemsWord ws cRt.2) oR →
      SideSpec Cat ws legD K i 1 2 (WordNode.dualWord (Cat.pws ws (Cat.ports ws cJ.1))) (itemsWord ws cL.1)
        (itemsWord ws cLt.2) oL →
      seamsOf Cat ws legD cands i oR oL (rotPorts Cat ws cJ.1) 1 ((rotPorts Cat ws cJ.1).length - 1) = some ss →
      env tR = some xR → env tL = some xL →
      RotSideOK Cat ws Dt A legD jA jI i true cJ.1 cR.1 cRt.2 oR (ss.map Prod.fst) xR (envK tR) ∧
        RotSideOK Cat ws Dt A legD jA jI i false cJ.1 cL.1 cLt.2 oL (ss.map Prod.snd) xL (envK tL))
    (hne : A.Nonempty) (hA : ∀ α : PlusVarKey → Option (Fin d),
      (∃ (ρ : Dt.H) (m : DenMat Dt), Dt.denC P.X (Cat.plusProgram ws) ρ (flatten Cat ws (Δ'.term (plusKinds Cat ws))) α
        (rotDiscKeysS Cat ws legD K legs jA jI i tR tL j k dk) = some m ∧ m.2.2 ≠ 0) →
      (∃ α'' ∈ A, ∀ key ∈ dk, α'' key = α key) →
      ∃ α' ∈ A, ∀ key ∈ rotDiscKeysS Cat ws legD K legs jA jI i tR tL j k dk, α' key = α key) :
    PTSim Dt P.X (Cat.plusProgram ws) A x (rotTextKeys Cat ws legs i tR tL j k envK)
      (flatten Cat ws (Δ'.term (plusKinds Cat ws))) (rotDiscKeysS Cat ws legD K legs jA jI i tR tL j k dk) := by
  obtain ⟨xR, xL, xJ, lR, lL, lJ, cJ, cR, cL, cLt, cRt, hxR, hxL, hxJ, hlR, hlL, hlJ', hcJ, hcR, hc_l, hcLt, hcRt,
    rfl⟩ := nodePlus_rotMap_eq Cat ws legT hx
  obtain ⟨lR', lL', lJ', cJ', cR', cL', cLt', cRt', oR, oL, ss, hlR', hlL', hlJ'', hcJ', hcR', hc_l', hcLt', hcRt',
    hn, sR, sL, hss, -, hreg, hkeys⟩ := rotMapRegrouped_data Cat ws legD cands (jA := jA) (jI := jI) dk hΔ
  rw [hlR, Option.some.injEq] at hlR'
  rw [hlL, Option.some.injEq] at hlL'
  rw [hlJ', Option.some.injEq] at hlJ''
  subst hlR' hlL' hlJ''
  rw [hcJ, Option.some.injEq] at hcJ'
  rw [hcR, Option.some.injEq] at hcR'
  rw [hc_l, Option.some.injEq] at hc_l'
  rw [hcLt, Option.some.injEq] at hcLt'
  rw [hcRt, Option.some.injEq] at hcRt'
  subst hcJ' hcR' hc_l' hcLt' hcRt'
  obtain ⟨okR, okL⟩ := hsides lR lL lJ cJ cR cL cLt cRt oR oL ss xR xL hlR hlL hlJ' hcJ hcR hc_l hcLt hcRt hn sR sL
    hss hxR hxL
  have hRG' := hRG _ hreg
  rw [hkeys] at hRG'
  rw [rotTextKeys_eq Cat ws envK hlR hlL hlJ' hcJ hcR hc_l hcLt hcRt]
  simp only [hn]
  set Qp := dualPorts (Cat.ports ws cJ.1) with hQp
  set GT := CExpr.comp (.tensor (Cat.idPorts ws (Cat.ports ws cR.1)) (Cat.sideE ws Qp true cL.1 cLt.2 xL))
    (.tensor (Cat.sideE ws Qp true cR.1 cRt.2 xR) (Cat.idPorts ws (Cat.ports ws cLt.2))) with hGT
  set GD := CExpr.comp (.tensor (Cat.idPorts ws (Cat.ports ws cR.1)) (rotSideRegrouped Cat ws cJ.1 oL (ss.map Prod.snd)))
    (.tensor (rotSideRegrouped Cat ws cJ.1 oR (ss.map Prod.fst)) (Cat.idPorts ws (Cat.ports ws cLt.2))) with hGD
  set xD := flatten Cat ws (dJ.term (plusKinds Cat ws)) with hxD
  set kL := sideKeys Cat ws i false Qp true cL.1 cLt.2 (envK tL)
  set kR := sideKeys Cat ws i true Qp true cR.1 cRt.2 (envK tR)
  set cL' := rotChainKeys legD i false (Cat.ports ws cJ.1).length (rotPorts Cat ws cJ.1).length jA jI oL
  set cR' := rotChainKeys legD i true (Cat.ports ws cJ.1).length (rotPorts Cat ws cJ.1).length jA jI oR
  have hc2 : rotRegroupedE Cat ws oR oL (ss.map Prod.fst) (ss.map Prod.snd) cJ cR cL cLt xD =
      rotOuterE Cat ws (Cat.ports ws (cR.1 ++ cL.1)) Qp (Cat.ports ws cJ.1) (Cat.ports ws cJ.2 ++ Cat.ports ws cJ.1)
        GD xD := rfl
  rw [hc2] at hRG'
  -- lengths
  have lGT : (kL ++ kR).length = plusVarCount GT := by
    rw [hGT]; simp only [plusVarCount, plusVarCount_idPorts, List.length_append, Nat.zero_add, Nat.add_zero]
    rw [okL.1, okR.1]
  have lGD : (cL' ++ cR').length = plusVarCount GD := by
    rw [hGD]; simp only [plusVarCount, plusVarCount_idPorts, List.length_append, Nat.zero_add, Nat.add_zero]
    rw [okL.2.1, okR.2.1]
  -- the sides agree at the valuations of A
  have hG : ∀ α ∈ A, ∀ ρ, Dt.denC P.X (Cat.plusProgram ws) ρ GT α (kL ++ kR) =
      Dt.denC P.X (Cat.plusProgram ws) ρ GD α (cL' ++ cR') := by
    intro α hα ρ
    have sideEq : ∀ (isR : Bool) (cS cT : List Item) (o : Option (RotSide P)) (ss' : List (Option (RotSide P)))
        (xs : CExpr P.R.signature) (xk : List PlusVarKey),
        SideSpec Cat ws legD K i (if isR then 0 else 1) (if isR then 3 else 2)
          (WordNode.dualWord (Cat.pws ws (Cat.ports ws cJ.1))) (itemsWord ws cS) (itemsWord ws cT) o →
        RotSideOK Cat ws Dt A legD jA jI i isR cJ.1 cS cT o ss' xs xk → ∀ ρ',
        Dt.denC P.X (Cat.plusProgram ws) ρ' (Cat.sideE ws Qp true cS cT xs) α
            (sideKeys Cat ws i isR Qp true cS cT xk) =
          Dt.denC P.X (Cat.plusProgram ws) ρ' (rotSideRegrouped Cat ws cJ.1 o ss') α
            (rotChainKeys legD i isR (Cat.ports ws cJ.1).length (rotPorts Cat ws cJ.1).length jA jI o) := by
      intro isR cS cT o ss' xs xk hsp ok ρ'
      exact rotSide_denC Cat ws legD Dt F K jA jI α hsp ok.2.2.1
        (fun sp N M h1 h2 h3 ρ'' => ok.2.2.2.1 sp N M h1 h2 h3 ρ'' α hα)
        (fun h1 h2 ρ'' => ok.2.2.2.2 h1 h2 ρ'' α hα) ρ'
    have eL := sideEq false cL.1 cLt.2 oL _ xL (envK tL) sL okL
    have eR := sideEq true cR.1 cRt.2 oR _ xR (envK tR) sR okR
    have e1 : kL ++ kR = ([] ++ kL) ++ (kR ++ []) := by simp
    have e2 : cL' ++ cR' = ([] ++ cL') ++ (cR' ++ []) := by simp
    rw [e1, e2, hGT, hGD]
    have z0 : ∀ ps, ([] : List PlusVarKey).length = plusVarCount (Cat.idPorts ws ps) := fun ps => by
      simp [plusVarCount_idPorts]
    have l1 : ([] ++ kL).length = plusVarCount (CExpr.tensor (Cat.idPorts ws (Cat.ports ws cR.1))
        (Cat.sideE ws Qp true cL.1 cLt.2 xL)) := by
      simp only [plusVarCount, plusVarCount_idPorts, List.length_append, List.length_nil, Nat.zero_add]
      exact okL.1
    have l1' : ([] ++ cL').length = plusVarCount (CExpr.tensor (Cat.idPorts ws (Cat.ports ws cR.1))
        (rotSideRegrouped Cat ws cJ.1 oL (ss.map Prod.snd))) := by
      simp only [plusVarCount, plusVarCount_idPorts, List.length_append, List.length_nil, Nat.zero_add]
      exact okL.2.1
    refine denC_comp_congr Dt P.X _ ρ α l1 l1' ?_ ?_
    · exact denC_tensor_congr Dt P.X _ ρ α (z0 _) (z0 _) (fun _ => rfl) (eL ρ)
    · exact denC_tensor_congr Dt P.X _ ρ α okR.1 okR.2.1 eR rfl
  intro uT vT uD vD eT eD psT psD hT hD
  -- the regrouped disc expands, and so do the maps
  have hDC : Dt.denC P.X (Cat.plusProgram ws) (letI := Dt.grp; 1) (flatten Cat ws (Δ'.term (plusKinds Cat ws)))
      (fun _ => none) (rotDiscKeysS Cat ws legD K legs jA jI i tR tL j k dk) = some _ :=
    denC_of_expand Dt P.X _ hD
  rw [hRG'] at hDC
  have hcE : (CExpr.expandVars P.X (Cat.plusProgram ws)
      (rotOuterE Cat ws (Cat.ports ws (cR.1 ++ cL.1)) Qp (Cat.ports ws cJ.1) (Cat.ports ws cJ.2 ++ Cat.ports ws cJ.1)
        GD xD)).isSome := by
    rcases h : CExpr.expandVars P.X (Cat.plusProgram ws) (rotOuterE Cat ws (Cat.ports ws (cR.1 ++ cL.1)) Qp
      (Cat.ports ws cJ.1) (Cat.ports ws cJ.2 ++ Cat.ports ws cJ.1) GD xD) with _ | e
    · rw [denC_none Dt P.X _ h] at hDC; cases hDC
    · rfl
  have xsub : ∀ {G' x' : CExpr P.R.signature},
      (CExpr.expandVars P.X (Cat.plusProgram ws) (rotOuterE Cat ws (Cat.ports ws (cR.1 ++ cL.1)) Qp
        (Cat.ports ws cJ.1) (Cat.ports ws cJ.2 ++ Cat.ports ws cJ.1) G' x')).isSome →
      ∃ u v e ps, CExpr.expandVars P.X (Cat.plusProgram ws) x' = some (⟨u, v, e⟩, ps) := by
    intro G' x' h
    obtain ⟨E, h⟩ := Option.isSome_iff_exists.mp h
    obtain ⟨E, ps⟩ := E
    unfold rotOuterE at h
    obtain ⟨_, _, _, _, _, _, _, _, h2⟩ := expandVars_comp_some P.X _ h
    obtain ⟨_, _, _, _, _, _, _, _, h3⟩ := expandVars_comp_some P.X _ h2
    obtain ⟨_, _, _, _, _, _, _, h4, _⟩ := expandVars_comp_some P.X _ h3
    obtain ⟨_, _, _, _, _, _, _, _, _, h5⟩ := expandVars_tensor_some P.X _ h4
    obtain ⟨u, v, _, _, e, _, ps, _, h6, _⟩ := expandVars_tensor_some P.X _ h5
    exact ⟨u, v, e, ps, h6⟩
  obtain ⟨uJ, vJ, eJ, psJ, hEJ⟩ := xsub (Option.isSome_iff_exists.mpr ⟨_, hT⟩)
  obtain ⟨uJD, vJD, eJD, psJD, hEJD⟩ := xsub hcE
  have hchild := hJ xJ hxJ uJ vJ uJD vJD eJ eJD psJ psJD hEJ hEJD
  have hX : ∀ α ∈ A, ∀ ρ, Dt.denC P.X (Cat.plusProgram ws) ρ xJ α (envK j) =
      Dt.denC P.X (Cat.plusProgram ws) ρ xD α dk := by
    intro α hα ρ
    rw [denC_of_expand Dt P.X _ hEJ, denC_of_expand Dt P.X _ hEJD]
    exact congrArg some (denMat_mk_eq Dt hchild.1 hchild.2.1 (hchild.2.2.1 ρ α hα))
  have main : ∀ α ∈ A, ∀ ρ, Dt.denC P.X (Cat.plusProgram ws) ρ
      (rotOuterE Cat ws (Cat.ports ws (cR.1 ++ cL.1)) Qp (Cat.ports ws cJ.1) (Cat.ports ws cJ.2 ++ Cat.ports ws cJ.1)
        GT xJ) α ((kL ++ kR) ++ envK j) =
      Dt.denC P.X (Cat.plusProgram ws) ρ (flatten Cat ws (Δ'.term (plusKinds Cat ws))) α
        (rotDiscKeysS Cat ws legD K legs jA jI i tR tL j k dk) := by
    intro α hα ρ
    rw [hRG' ρ α]
    exact denC_rotOuter_congr Cat ws Dt P.X _ _ _ _ α lGT lGD (hlJ xJ hxJ) hldk (hG α hα) (hX α hα) ρ
  obtain ⟨α₀, hα₀⟩ := hne
  have w := main α₀ hα₀ (letI := Dt.grp; 1)
  rw [denC_of_expand Dt P.X _ hT, denC_of_expand Dt P.X _ hD, Option.some.injEq] at w
  obtain ⟨hu, hv, -⟩ := denMat_eq Dt w
  refine ⟨hu, hv, fun ρ α hα => ?_, fun ρ α hnz => ?_⟩
  · have e := main α hα ρ
    rw [denC_of_expand Dt P.X _ hT, denC_of_expand Dt P.X _ hD, Option.some.injEq] at e
    exact (denMat_eq Dt e).2.2
  · -- the disc of the map does not vanish at some lift
    have hnx : ¬ ∀ ρ' (m : DenMat Dt), Dt.denC P.X (Cat.plusProgram ws) ρ' xD α dk = some m → m.2.2 = 0 := by
      intro hall
      have z := denC_rotOuter_zero Cat ws Dt P.X (Cat.ports ws (cR.1 ++ cL.1)) Qp (Cat.ports ws cJ.1)
        (Cat.ports ws cJ.2 ++ Cat.ports ws cJ.1) α lGD hldk hall ρ
      have e := hRG' ρ α
      rw [denC_of_expand Dt P.X _ hD] at e
      exact hnz (z _ e.symm)
    obtain ⟨ρ', m, hm, hm0⟩ : ∃ (ρ' : Dt.H) (m : DenMat Dt), Dt.denC P.X (Cat.plusProgram ws) ρ' xD α dk = some m ∧
        m.2.2 ≠ 0 := by
      by_contra hc
      exact hnx fun ρ' m hm => by_contra fun h0 => hc ⟨ρ', m, hm, h0⟩
    rw [denC_of_expand Dt P.X _ hEJD, Option.some.injEq] at hm
    subst hm
    obtain ⟨α'', hα'', hag⟩ := hchild.2.2.2 ρ' α hm0
    exact hA α ⟨ρ, _, denC_of_expand Dt P.X _ hD, hnz⟩ ⟨α'', hα'', hag⟩

end Assembly

end SymPlGH.Paper.Section14Record
