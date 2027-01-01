module

public import SymPlGH.Paper.Section14PlusKeyRotSide
public import SymPlGH.Paper.Section14PlusKeyRotD
public import SymPlGH.Paper.Section14PlusDiscFamilyVarSpecs

/-!
# Agreement at the transport keys of a rotated form

The two sides of the key lookup use the same split of the middle target.
Each permutation is calculated from precisely the ports preceding the key.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Composite SymPlGH.Evaluation.Odd.Record

attribute [local instance] Classical.propDecidable
variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit} {r : Record}
  {X : CompressedExpansion P.R.signature} {H : Type} [Group H] {σ : Fin P.R.letters → H}
set_option quotPrecheck false
set_option hygiene false

local notation "𝐖" => Cat.plusProgram r.program
local notation "𝐊" => plusKinds Cat r.program
local notation "𝐋" => r.exprLegs K
local notation "𝐥" => Record.discLeg Cat K r
local notation "ΔP" => Disc Letter (Section14Composite.Piece P)

/-- A bank current appearing as a side target is listed because the wire itself is listed. -/
private theorem rot_target_perm {i ji ja : ℕ} {Yf : Word} {cS cT : List Item} {o : Option (RotSide P)}
    (hσb : ∀ M, Cat.bank M → σ (X.letterOf (M,true)) = 1)
    (hspec : SideSpec Cat r.program 𝐥 K i ji ja Yf (itemsWord r.program cS) (itemsWord r.program cT) o)
    (hw : RotSideWires o cS cT) :
    wordPerm σ ((Cat.pws r.program (tgtPortsO Cat r.program (sideCurs o))).map X.letterOf) = 1 := by
  cases o with
  | none => simp [sideCurs, tgtPortsO, PlusCatalogue.pws]
  | some sp =>
    obtain ⟨a,b,N,_,_,_,hbk,_,hb,_,hc⟩ := sideSpec_some_wires Cat hspec (hw.2 sp rfl)
    let M := Cat.trW (WordNode.dualWord Yf) N
    have hm : (M, true) ∈ Cat.letters := Cat.wl_listed b _ (by rw [hb]; exact List.mem_cons_self)
    have hs := hσb M hbk
    rw [hc]
    simp [tgtPortsO, PlusCatalogue.pws, portWordAt, Cat.word_leafAddr r.program _ hm, hs, M]

set_option maxHeartbeats 1800000 in
/-- Text lift at the same successful split as the disc. -/
theorem wordPerm_rot_trans_T {i tR tL j k : ℕ}
    {legT : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature} {cands : Bool → List Letter}
    {env : ℕ → Option (CExpr P.R.signature)} {envK : ℕ → List PlusVarKey}
    {x₀ : CExpr P.R.signature} {dJ : Option (ΔP)} {Δ : ΔP}
    (he : r.exprs[i]? = some (.rotMap tR tL j k))
    (hσ : ∀ a : Letter, σ (X.letterOf (a.1, !a.2)) = (σ (X.letterOf a))⁻¹)
    (hσb : ∀ M, Cat.bank M → σ (X.letterOf (M,true)) = 1)
    (htr : ∀ L M, Cat.trF r.program L M = Cat.trW (Cat.pws r.program L) M)
    (hrs : r.RotSides) (hne : ∀ p < r.program.length, r.program.word p ≠ [])
    (hrot : ∀ W w, ∃ x y, (K.transport W w true).src = x :: W ∧ (K.transport W w true).tgt = W ++ [y])
    (hkJ : ∀ key ∈ envK j, key.node ≠ i)
    (hx : Cat.nodePlus r.program legT K 𝐋 env i (.rotMap tR tL j k) = some x₀)
    (hΔ : rotMapDisc' Cat r.program 𝐥 cands K 𝐋 dJ i tR tL j k = some Δ)
    {m t : ℕ} {s : Bool}
    (hk : (rotTextKeys Cat r.program 𝐋 i tR tL j k envK)[m]? = some (.trans i s t)) :
    ∃ lJ cJ, 𝐋 j = some lJ ∧ splitItems r.program k lJ.2 = some cJ ∧
      wordPerm σ ((CExpr.cctx X 𝐖 x₀).getD m []) =
        wordPerm σ ((WordNode.dualWord (Cat.pws r.program ((rotPorts Cat r.program cJ.1).take t))).map X.letterOf) := by
  unfold rotMapDisc' at hΔ
  split at hΔ
  · rename_i d lR lL lJ e2 e3 e4
    split at hΔ
    · rename_i cJ cR cL cLt cRt f1 f2 f3 f4 f5
      split_ifs at hΔ with hn
      split at hΔ
      · rename_i oR oL g1 g2
        refine ⟨lJ,cJ,e4,f1,?_⟩
        obtain ⟨hR,hL,hwR,hwL,-⟩ :=
          Record.rotMap_specs he e2 e3 e4 f1 f2 f3 f4 f5 g1 g2 hrs hne hrot
        rw [rotTextKeys_eq_layer htr e2 e3 e4 f1 f2 f3 f4 f5 hn hR hL hwR hwL] at hk
        have hkm : m < (layerKeys i (dualPorts (Cat.ports r.program cJ.1)) (sideCurs oR) (sideCurs oL)).length := by
          by_contra! hm
          rw [List.getElem?_append_right hm] at hk
          exact hkJ _ (List.mem_of_getElem? hk) rfl
        rw [List.getElem?_append_left hkm] at hk
        simp only [PlusCatalogue.nodePlus, e2, e3, e4, f1, f2, f3, f4, f5, hn, Option.bind_some, Option.map_some] at hx
        obtain ⟨xR, -, h1⟩ := Option.bind_eq_some_iff.mp hx
        obtain ⟨xL, -, h2⟩ := Option.bind_eq_some_iff.mp h1
        obtain ⟨xJ, -, h3⟩ := Option.bind_eq_some_iff.mp h2
        obtain rfl := Option.some.inj h3
        rw [(rotNode_layer_eq Cat (c₁ := cJ.1) htr xR xL hR hL hwR hwL).2]
        obtain ⟨s',t',-,heq,hp⟩ := wordPerm_rot_layer Cat r.program X σ hσ i cJ.1 _ _
          (Cat.ports r.program (cR.1 ++ cL.1)) (Cat.ports r.program cJ.2 ++ Cat.ports r.program cJ.1)
          xJ m _ (rot_target_perm hσb hR hwR) (rot_target_perm hσb hL hwL) hk
        cases heq
        exact hp
      · cases hΔ
    · cases hΔ
  · cases hΔ

/-- The transport pairing hypothesis for the reader lift at this rotation. -/
theorem wordPerm_rot_trans_pair {i tR tL j k : ℕ}
    {legT : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature} {cands : Bool → List Letter}
    {env : ℕ → Option (CExpr P.R.signature)} {penv : ℕ → NodeParts P}
    {envK : ℕ → List PlusVarKey} {envKP : ℕ → KeyParts}
    (he : r.exprs[i]? = some (.rotMap tR tL j k))
    (hpws : ∀ ps, Cat.Listed (Cat.pws r.program ps))
    (hσ : ∀ a : Letter, σ (X.letterOf (a.1, !a.2)) = (σ (X.letterOf a))⁻¹)
    (hbank : ∀ (Y : Word) (M : ℕ), Cat.bank M → Cat.bank (Cat.trW Y M))
    (hσb : ∀ M, Cat.bank M → σ (X.letterOf (M,true)) = 1)
    (htr : ∀ L M, Cat.trF r.program L M = Cat.trW (Cat.pws r.program L) M)
    (hrs : r.RotSides) (hne : ∀ p < r.program.length, r.program.word p ≠ [])
    (hrot : ∀ W w, ∃ x y, (K.transport W w true).src = x :: W ∧ (K.transport W w true).tgt = W ++ [y])
    (hdk : ∀ key ∈ (envKP j).disc, key.node ≠ i)
    (hkJ : ∀ key ∈ envK j, key.node ≠ i) :
    ∀ x₀ Δ, Cat.nodePlus r.program legT K 𝐋 env i (.rotMap tR tL j k) = some x₀ →
      rotMapDisc' Cat r.program 𝐥 cands K 𝐋 (penv j).disc i tR tL j k = some Δ →
      ∀ (m m' : ℕ) (s : Bool) (t : ℕ),
        (rotDiscKeysS Cat r.program 𝐥 K 𝐋 seamCtrA seamCtrI i tR tL j k (envKP j).disc)[m]? = some (.trans i s t) →
        (rotTextKeys Cat r.program 𝐋 i tR tL j k envK)[m']? = some (.trans i s t) →
        (CExpr.cocc (flatten Cat r.program (Disc.term 𝐊 Δ)))[m]? = some false →
        wordPerm σ ((CExpr.cctx X 𝐖 (flatten Cat r.program (Disc.term 𝐊 Δ))).getD m []) =
          wordPerm σ ((CExpr.cctx X 𝐖 x₀).getD m' []) := by
  intro x₀ Δ hx hΔ m m' s t hD hT _
  have hi : r.exprs.getD i (.cup 0) = .rotMap tR tL j k := by rw [List.getD_eq_getElem?_getD, he]; rfl
  obtain ⟨lJ,cJ,e,f,hd⟩ := wordPerm_rot_trans_D hi hpws hσ hbank hσb hdk hΔ hD
  obtain ⟨lJ',cJ',e',f',ht⟩ := wordPerm_rot_trans_T he hσ hσb htr hrs hne hrot hkJ hx hΔ hT
  rw [e] at e'
  cases e'
  rw [f] at f'
  cases f'
  exact hd.trans ht.symm

end SymPlGH.Paper.Section14Record
