module

public import SymPlGH.Even.Direct.GatherBigonFuse
public import SymPlGH.Even.Direct.White.WhitePetalGather

/-!
# The owner of a fused disk of the interior of a chord

Lemma 14.23.a, Lemma 14.20 (Section 14). The fusion of a disk writes
an owner `J (ω_B ⊗ ω_A)` that the gather writes (`DiskFuse.fusedGather`). When it has no vacuum of the bank `false`,
the owner is natural for the passage of `A_L` (`DiskFuse.noneNatural`); when it has one, `ω`, the owner reads it as its
last factor on its current, with the empty word and the factor of the bank `true` natural for that passage
(`DiskFuse.lastFactor`); the owner with that factor unglued is then natural for the passage
(`ReplayTable.unglueLast_natural`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Record.Direct.LiveMap SymPlGH.Record.Direct.ReplayTable

namespace ReplayTable.FoldedExtraction

variable {K : Type} [Field K] [StarRing K] {T : ReplayTable K} {X : T.FoldedExtraction}

/-- **The fused owner of a disk reads the boundary ports of the disk**, in their order (Section 14). -/
theorem DiskFuse.row {M : LiveMap} {D : ClearData} (hW : D.Written T M) {O rest : List MacroVertex}
    {IO : List ℕ} {Bd : List (ℕ × Bool)} (H : X.DiskFuse M D O rest IO Bd) : (X.fusedOwner D.m O IO Bd).2 = Bd :=
  (X.fuseWrite_spec D.m O IO Bd hW.wf (fuseD_nodes M D hW H.hold) H.kinds H.ports H.nd H.bd_out H.bdNd
    (fuseD_inNames M D hW H.hold H.ports) H.oldBased H.plane H.joined).2.2.2.2.1

/-- **The fused owner of a disk is a node the gather writes** (Section 14). -/
theorem DiskFuse.fusedGather {M : LiveMap} {D : ClearData} (hW : D.Written T M) {O rest : List MacroVertex}
    {IO : List ℕ} {Bd : List (ℕ × Bool)} (H : X.DiskFuse M D O rest IO Bd) :
    T.GatherNode (X.fuseD D O rest IO Bd).m (X.fusedOwner D.m O IO Bd) := by
  have W : WrittenData T M D.m D.hostIn D.legs (T.stemPhysical M D.root D.stem D.fringe) D.old D.root D.stem
      D.fringe := hW
  have hn := fuseD_nodes M D hW H.hold
  have in_names := fuseD_inNames M D hW H.hold H.ports
  obtain ⟨-, -, -, -, rowEq, nf, -, -, -, -, words', -⟩ := X.fuseWrite_spec D.m O IO Bd W.wf hn H.kinds H.ports H.nd
    H.bd_out H.bdNd in_names H.oldBased H.plane H.joined
  refine ⟨X.fusedOwner_recordNode D.m O IO Bd W.wf hn H.kinds H.ports H.nd H.bd_out H.bdNd in_names H.oldBased H.plane
    H.joined H.recNodes, fun ⟨l, el⟩ => (by cases el), fun recipe hr => ?_, fun p hp a ha => ?_⟩
  · simp only [fusedOwner, Sum.inr.injEq] at hr
    subst hr
    exact nf.ownerForm
  · have e₁ : (X.fusedOwner D.m O IO Bd).2 = Bd := rowEq
    rw [e₁] at hp
    have hb := List.mem_append_right IO (List.mem_map_of_mem (f := Prod.fst) hp)
    change a ∈ macroWord (X.fuseWrite D.m O IO Bd) p.1 at ha
    rw [words' p.1 (in_names p.1 hb) (H.bd_out p hp)] at ha
    exact (H.oldBased p.1 hb).1 a ha

/-- **A fused owner without a vacuum of the bank `false` is natural** for the passage of `A_L` Lemmas 14.20 and 14.23:
its factors are the factor of the bank `true` and the identity of the empty word. -/
theorem DiskFuse.noneNatural {M : LiveMap} {D : ClearData} (hW : D.Written T M) {O rest : List MacroVertex}
    {IO : List ℕ} {Bd : List (ℕ × Bool)} (H : X.DiskFuse M D O rest IO Bd)
    (hfa : (X.fusedNode D.m O IO Bd).2.fa = none) :
    IsNaturalState T.alphabet.dim T.q (T.pass false)
      ((X.fusedOwner D.m O IO Bd).2.flatMap (portWord (macroWord (X.fuseD D O rest IO Bd).m)))
      (nodeState T.alphabet (X.fuseD D O rest IO Bd).m.1 (macroWord (X.fuseD D O rest IO Bd).m)
        (X.fusedOwner D.m O IO Bd)) := by
  have W : WrittenData T M D.m D.hostIn D.legs (T.stemPhysical M D.root D.stem D.fringe) D.old D.root D.stem
      D.fringe := hW
  have hn := fuseD_nodes M D hW H.hold
  have in_names := fuseD_inNames M D hW H.hold H.ports
  obtain ⟨-, -, -, -, rowEq, nf, rt, -, -, -, -, -⟩ := X.fuseWrite_spec D.m O IO Bd W.wf hn H.kinds H.ports H.nd
    H.bd_out H.bdNd in_names H.oldBased H.plane H.joined
  have fits := X.fuseWrite_fits D.m O IO Bd W.wf hn in_names H.oldBased
  obtain ⟨vb, va, J, eR, hvb, -, natJ⟩ := nf
  simp only [ownerRecipe, Expr.comp.injEq, Expr.tensor.injEq] at eR
  obtain ⟨⟨rfl, rfl⟩, rfl⟩ := eR
  obtain ⟨⟨-, tJ, hft⟩, -, htgt0⟩ := rt
  have e₁ : (X.fusedOwner D.m O IO Bd).2 = Bd := rowEq
  have ha : T.FactorNatural (X.fuseWrite D.m O IO Bd).1 false
      (X.vexprE (X.fuseF D.m O IO Bd) (X.fusedNode D.m O IO Bd).2.fa) := by
    rw [hfa]
    exact Or.inl ⟨_, rfl, fits.empty⟩
  have N := ownerState_natural (factorNatural_vexprE fits.empty fits.letter false _ hvb) ha tJ hft.symm (natJ false)
  show IsNaturalState T.alphabet.dim T.q (T.pass false)
    ((X.fusedOwner D.m O IO Bd).2.flatMap (portWord (macroWord (X.fuseWrite D.m O IO Bd))))
    (fun y => (X.ownerRecipe (X.fuseF D.m O IO Bd) (X.fusedNode D.m O IO Bd).2).eval T.alphabet
      (X.fuseWrite D.m O IO Bd).1 y [])
  rw [e₁, ← htgt0]
  exact N

/-- **A fused owner with a vacuum of the bank `false` reads it as its last factor** (Section 14): the vacuum `ω`
of the bank `false` on the empty word and its current, the factor of the bank `true` natural for the passage of `A_L`,
the map typed and natural for it, from the target of the first factor and the current to the words of the ports. -/
theorem DiskFuse.lastFactor {M : LiveMap} {D : ClearData} (hW : D.Written T M) {O rest : List MacroVertex}
    {IO : List ℕ} {Bd : List (ℕ × Bool)} (H : X.DiskFuse M D O rest IO Bd) {ω : ℕ}
    (hfa : (X.fusedNode D.m O IO Bd).2.fa = some ω) :
    (X.fusedOwner D.m O IO Bd).1 = .inr (.comp (.tensor (X.vexprE (X.fuseF D.m O IO Bd) (X.fusedNode D.m O IO Bd).2.fb)
      (.coupon ω (X.fuseF D.m O IO Bd).e₀ ((X.fuseF D.m O IO Bd).letter (X.vacLetter ω) true)))
      (X.fusedNode D.m O IO Bd).2.map) ∧
    (X.fuseD D O rest IO Bd).m.1.word (X.fuseF D.m O IO Bd).e₀ = [] ∧
    (X.vexprE (X.fuseF D.m O IO Bd) (X.fusedNode D.m O IO Bd).2.fb).src (X.fuseD D O rest IO Bd).m.1 = [] ∧
    (X.fusedNode D.m O IO Bd).2.map.src (X.fuseD D O rest IO Bd).m.1 =
      (X.vexprE (X.fuseF D.m O IO Bd) (X.fusedNode D.m O IO Bd).2.fb).tgt (X.fuseD D O rest IO Bd).m.1 ++
        (X.fuseD D O rest IO Bd).m.1.word ((X.fuseF D.m O IO Bd).letter (X.vacLetter ω) true) ∧
    (X.fusedNode D.m O IO Bd).2.map.tgt (X.fuseD D O rest IO Bd).m.1 =
      (X.fusedOwner D.m O IO Bd).2.flatMap (portWord (macroWord (X.fuseD D O rest IO Bd).m)) ∧
    (X.fuseD D O rest IO Bd).m.1.word ((X.fuseF D.m O IO Bd).letter (X.vacLetter ω) true) = [(X.vacLetter ω,true)] ∧
    ω ∈ T.vacua false ∧ (X.fusedNode D.m O IO Bd).2.map.Typed (X.fuseD D O rest IO Bd).m.1 ∧
    T.FactorNatural (X.fuseD D O rest IO Bd).m.1 false
      (X.vexprE (X.fuseF D.m O IO Bd) (X.fusedNode D.m O IO Bd).2.fb) ∧
    IsNaturalMap T.alphabet.dim T.q (T.pass false) ((X.fusedNode D.m O IO Bd).2.map.src (X.fuseD D O rest IO Bd).m.1)
      ((X.fusedNode D.m O IO Bd).2.map.tgt (X.fuseD D O rest IO Bd).m.1)
      ((X.fusedNode D.m O IO Bd).2.map.eval T.alphabet (X.fuseD D O rest IO Bd).m.1) := by
  rw [show (X.fuseD D O rest IO Bd).m = X.fuseWrite D.m O IO Bd from rfl]
  have W : WrittenData T M D.m D.hostIn D.legs (T.stemPhysical M D.root D.stem D.fringe) D.old D.root D.stem
      D.fringe := hW
  have hn := fuseD_nodes M D hW H.hold
  have in_names := fuseD_inNames M D hW H.hold H.ports
  obtain ⟨-, -, -, -, rowEq, nf, rt, -, -, -, -, -⟩ := X.fuseWrite_spec D.m O IO Bd W.wf hn H.kinds H.ports H.nd
    H.bd_out H.bdNd in_names H.oldBased H.plane H.joined
  have fits := X.fuseWrite_fits D.m O IO Bd W.wf hn in_names H.oldBased
  obtain ⟨vb, va, J, eR, hvb, hva, natJ⟩ := nf
  simp only [ownerRecipe, Expr.comp.injEq, Expr.tensor.injEq] at eR
  obtain ⟨⟨rfl, rfl⟩, rfl⟩ := eR
  obtain ⟨⟨⟨-, -⟩, tJ, hft⟩, hsrc0, htgt0⟩ := rt
  have hsrcs := List.append_eq_nil_iff.mp
    (show (X.vexprE (X.fuseF D.m O IO Bd) (X.fusedNode D.m O IO Bd).2.fb).src (X.fuseWrite D.m O IO Bd).1 ++
      (X.vexprE (X.fuseF D.m O IO Bd) (X.fusedNode D.m O IO Bd).2.fa).src (X.fuseWrite D.m O IO Bd).1 = [] from hsrc0)
  have hω : ω ∈ T.vacua false := by
    rw [hfa] at hva
    rcases hva with ⟨w, hw, -⟩ | ⟨l, hl, x, y, hxy⟩
    · cases hw
    · simp only [vexprE, Expr.coupon.injEq] at hxy
      rw [hxy.1]
      exact hl
  have e₁ : (X.fusedOwner D.m O IO Bd).2 = Bd := rowEq
  refine ⟨?_, fits.empty, hsrcs.1, ?_, ?_, fits.letter false ω hω true, hω, tJ,
    factorNatural_vexprE fits.empty fits.letter false _ hvb, natJ false⟩
  · show Sum.inr (X.ownerRecipe _ _) = _
    rw [ownerRecipe, hfa]
    rfl
  · rw [← hft, hfa]
    rfl
  · rw [e₁]
    exact htgt0

end ReplayTable.FoldedExtraction

end SymPlGH.Record.Direct
