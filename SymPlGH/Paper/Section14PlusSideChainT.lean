module

public import SymPlGH.Paper.Section14PlusSideChainInv
public import SymPlGH.Paper.Section14PlusSideChainSplit
public import SymPlGH.Paper.Section14PlusRotSideChainHyps

/-!
# The pieces of a side of a rotated form as expressions with codes (proof of Lemma 14.36, with Lemma 14.43)

The leaves of the transport of a current past ports with its current legs bent (`bendE`, `PlusCatalogue.transF`)
and of the chain of a side (`rotChainE`) code identities, readers, local tensors and parts with no prescribed code:

* `codesA_idPorts_inv`: the identity of a list of ports codes the identity of its word;
* `codesA_leaf_inv`: the identity of the leaf of a listed letter codes the identity of the letter;
* `codesA_cup_inv`, `codesA_cap_inv`: the cup and the cap of the leaf of a listed letter code parts with no
  prescribed code between the letter and its dual.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Record
  SymPlGH.Evaluation.Odd.Record SymPlGH.Paper.Section14Record.CodedE

attribute [local instance] Classical.propDecidable
attribute [local instance] PTData.grp

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram) {d : ℕ} {Dt : PTData P.R.signature d}

theorem idPorts_varCount : ∀ D : List (ℕ × Bool), CExpr.varCount (Cat.idPorts ws D) = 0
  | [] => rfl
  | [_] => rfl
  | _ :: q :: ps => by
      show 0 + CExpr.varCount (Cat.idPorts ws (q :: ps)) = 0
      rw [idPorts_varCount (q :: ps)]

/-- The expansion of the identity of a list of ports: an expression of value one on the word of the ports. -/
theorem expand_idPorts_one :
    ∀ D : List (ℕ × Bool), ∃ (w : List (Fin P.R.letters)) (e : Expr P.R.signature w w),
      CExpr.expandVars P.X (Cat.plusProgram ws) (Cat.idPorts ws D) = some (⟨w, w, e⟩, []) ∧
        w = (Cat.pws ws D).map P.X.letterOf ∧ Expr.value Dt.dim Dt.mat e = 1
  | [] => ⟨_, _, rfl, by simp [portWordAt, PlusCatalogue.pws, PlusCatalogue.word_emptyAddr], rfl⟩
  | [p] => ⟨_, _, rfl, by simp [PlusCatalogue.pws], rfl⟩
  | p :: q :: ps => by
      obtain ⟨w, e, he, hw, hv⟩ := expand_idPorts_one (q :: ps)
      refine ⟨(portWordAt (Cat.plusProgram ws) p).map P.X.letterOf ++ w,
        Expr.tensor (Expr.id ((portWordAt (Cat.plusProgram ws) p).map P.X.letterOf)) e, ?_, ?_, ?_⟩
      · show CExpr.expandVars P.X (Cat.plusProgram ws) (.tensor (.identity p) (Cat.idPorts ws (q :: ps))) = _
        simp only [CExpr.expandVars, he]
        rfl
      · rw [hw]
        simp [PlusCatalogue.pws]
      · simp only [Expr.value, hv, Matrix.one_kronecker_one, Matrix.submatrix_one_equiv]

/-- **The identity of a list of ports codes the identity of its word.** -/
theorem codesA_idPorts_inv {D : List (ℕ × Bool)} {α : PlusVarKey → Option (Fin d)} {ks : List PlusVarKey}
    {u v : List (Fin P.R.letters)} {x : CodedE Dt u v}
    (h : CodesA (Dt := Dt) (X := P.X) (ws := Cat.plusProgram ws) (Cat.idPorts ws D) α ks x) :
    ks = [] ∧ x.Alike (idW (Dt := Dt) ((Cat.pws ws D).map P.X.letterOf)) := by
  obtain ⟨hk, e, he, hx⟩ := h.free_inv (idPorts_varCount Cat ws D)
  refine ⟨hk, hx.trans ?_⟩
  obtain ⟨w, e', he', hw, hv⟩ := expand_idPorts_one (Dt := Dt) Cat ws D
  rw [he'] at he
  simp only [Option.some.injEq, Prod.mk.injEq] at he
  obtain ⟨hu, hv', he⟩ := sigmaExpr_eq he.1
  subst hu hv'
  cases eq_of_heq he
  refine (alike_free e' (Expr.id w) rfl rfl (heq_of_eq hv)).trans (alike_idW_of_eq ?_)
  exact hw

/-- **The identity of the leaf of a listed letter codes the identity of the letter.** -/
theorem codesA_leaf_inv {a : Letter} (ha : a ∈ Cat.letters) {α : PlusVarKey → Option (Fin d)}
    {ks : List PlusVarKey} {u v : List (Fin P.R.letters)} {x : CodedE Dt u v}
    (h : CodesA (Dt := Dt) (X := P.X) (ws := Cat.plusProgram ws) (.identity (Cat.leafAddr ws a, false)) α ks x) :
    ks = [] ∧ x.Alike (idW (Dt := Dt) [P.X.letterOf a]) := by
  obtain ⟨hk, hx⟩ := h.identity_inv
  refine ⟨hk, hx.trans (alike_idW_of_eq ?_)⟩
  simp [portWordAt, Cat.word_leafAddr ws a ha]

/-- **The cup of the leaf of a listed current codes a part with no prescribed code** from the empty word to the
current and its dual. -/
theorem codesA_cup_inv {M : ℕ} (hM : (M, false) ∈ Cat.letters) {α : PlusVarKey → Option (Fin d)}
    {ks : List PlusVarKey} {u v : List (Fin P.R.letters)} {x : CodedE Dt u v}
    (h : CodesA (Dt := Dt) (X := P.X) (ws := Cat.plusProgram ws) (.cup (Cat.leafAddr ws (M, false), false)) α ks x) :
    ks = [] ∧ ∃ c : CodedE Dt [] [P.X.letterOf (M, false), P.X.letterOf (M, true)], c.IsFree ∧ x.Alike c := by
  obtain ⟨hk, e, he, hx⟩ := h.free_inv rfl
  refine ⟨hk, ?_⟩
  simp only [CExpr.expandVars, Option.map_eq_some_iff, Prod.mk.injEq] at he
  obtain ⟨e', -, hs, -⟩ := he
  obtain ⟨hu, hv, -⟩ := sigmaExpr_eq hs
  have hv' : v = [P.X.letterOf (M, false), P.X.letterOf (M, true)] := by
    rw [← hv]
    simp [portWordAt, Cat.word_leafAddr ws _ hM, WordNode.dualWord, dualLetter]
  exact ⟨(CodedE.free e).cast hu.symm hv', (IsFree.free e).cast _ _, hx.trans (alike_cast _ _ _).symm⟩

/-- **The cap of the leaf of a listed current codes a part with no prescribed code** from the dual of the current and
the current to the empty word. -/
theorem codesA_cap_inv {N : ℕ} (hN : (N, false) ∈ Cat.letters) {α : PlusVarKey → Option (Fin d)}
    {ks : List PlusVarKey} {u v : List (Fin P.R.letters)} {x : CodedE Dt u v}
    (h : CodesA (Dt := Dt) (X := P.X) (ws := Cat.plusProgram ws) (.cap (Cat.leafAddr ws (N, false), false)) α ks x) :
    ks = [] ∧ ∃ c : CodedE Dt [P.X.letterOf (N, true), P.X.letterOf (N, false)] [], c.IsFree ∧ x.Alike c := by
  obtain ⟨hk, e, he, hx⟩ := h.free_inv rfl
  refine ⟨hk, ?_⟩
  simp only [CExpr.expandVars, Option.map_eq_some_iff, Prod.mk.injEq] at he
  obtain ⟨e', -, hs, -⟩ := he
  obtain ⟨hu, hv, -⟩ := sigmaExpr_eq hs
  have hu' : u = [P.X.letterOf (N, true), P.X.letterOf (N, false)] := by
    rw [← hu]
    simp [portWordAt, Cat.word_leafAddr ws _ hN, WordNode.dualWord, dualLetter]
  exact ⟨(CodedE.free e).cast hu' hv.symm, (IsFree.free e).cast _ _, hx.trans (alike_cast _ _ _).symm⟩


/-- **The transport with its current legs bent** (`bendE`) codes the bent map (`CodedE.bendC`) of an expression coded
by the transported map, with parts with no prescribed code for the cup of `M` and the cap of `N`. -/
theorem codesA_bendE_inv {D : List (ℕ × Bool)} {N M : ℕ} {xC : CExpr P.R.signature}
    (hNt : (N, true) ∈ Cat.letters) (hNf : (N, false) ∈ Cat.letters) (hMt : (M, true) ∈ Cat.letters)
    (hMf : (M, false) ∈ Cat.letters) {α : PlusVarKey → Option (Fin d)} {kx : List PlusVarKey}
    (hkx : kx.length = CExpr.varCount xC) {u v : List (Fin P.R.letters)} {x : CodedE Dt u v}
    (h : CodesA (Dt := Dt) (X := P.X) (ws := Cat.plusProgram ws) (Section14Record.bendE Cat ws D N M xC) α kx x) :
    ∃ (z : CodedE Dt ((Cat.pws ws D).map P.X.letterOf ++ [P.X.letterOf (M, false)])
        ([P.X.letterOf (N, false)] ++ (Cat.pws ws D).map P.X.letterOf))
      (cup : CodedE Dt [] [P.X.letterOf (M, false), P.X.letterOf (M, true)])
      (cap : CodedE Dt [P.X.letterOf (N, true), P.X.letterOf (N, false)] []),
      CodesA (Dt := Dt) (X := P.X) (ws := Cat.plusProgram ws) xC α kx z ∧ cup.IsFree ∧ cap.IsFree ∧
        CodesA (Dt := Dt) (X := P.X) (ws := Cat.plusProgram ws) (.cup (Cat.leafAddr ws (M, false), false)) α [] cup ∧
        CodesA (Dt := Dt) (X := P.X) (ws := Cat.plusProgram ws) (.cap (Cat.leafAddr ws (N, false), false)) α [] cap ∧
        x.Alike (bendC (P.X.letterOf (N, false)) (P.X.letterOf (N, true)) (P.X.letterOf (M, false))
          (P.X.letterOf (M, true)) ((Cat.pws ws D).map P.X.letterOf) z cup cap) := by
  set WD := (Cat.pws ws D).map P.X.letterOf with hWD
  unfold Section14Record.bendE at h
  rw [show kx = [] ++ kx from rfl] at h
  obtain ⟨_, _, _, x1, x23, h1, h23, hx⟩ := h.comp_inv (by simp [CExpr.varCount, idPorts_varCount])
  rw [show kx = kx ++ [] from (List.append_nil kx).symm] at h23
  obtain ⟨_, _, _, x2, x3, h2, h3, hx23⟩ := h23.comp_inv
    (by simp [CExpr.varCount, hkx])
  -- the first layer
  obtain ⟨_, _, _, _, i1, t1, hi1, ht1, hx1⟩ := (show CodesA (Dt := Dt) (X := P.X) (ws := Cat.plusProgram ws) _ α
    ([] ++ []) x1 from h1).tensor_inv rfl
  obtain ⟨_, _, _, _, p1, c1, hp1, hc1, ht1'⟩ := (show CodesA (Dt := Dt) (X := P.X) (ws := Cat.plusProgram ws) _ α
    ([] ++ []) t1 from ht1).tensor_inv (idPorts_varCount Cat ws D).symm
  have ei1 := (codesA_leaf_inv Cat ws hNt hi1).2
  have ep1 := (codesA_idPorts_inv Cat ws hp1).2
  obtain ⟨-, cup, fcup, ec1⟩ := codesA_cup_inv Cat ws hMf hc1
  -- the second layer
  rw [show kx = [] ++ (kx ++ []) by simp] at h2
  obtain ⟨_, _, _, _, i2, t2, hi2, ht2, hx2⟩ := h2.tensor_inv rfl
  obtain ⟨uz, vz, _, _, z2, j2, hz2, hj2, ht2'⟩ := ht2.tensor_inv hkx
  have ei2 := (codesA_leaf_inv Cat ws hNt hi2).2
  have ej2 := (codesA_leaf_inv Cat ws hMt hj2).2
  -- the third layer
  obtain ⟨_, _, _, _, c3, t3, hc3, ht3, hx3⟩ := (show CodesA (Dt := Dt) (X := P.X) (ws := Cat.plusProgram ws) _ α
    ([] ++ []) x3 from h3).tensor_inv rfl
  obtain ⟨_, _, _, _, p3, j3, hp3, hj3, ht3'⟩ := (show CodesA (Dt := Dt) (X := P.X) (ws := Cat.plusProgram ws) _ α
    ([] ++ []) t3 from ht3).tensor_inv (idPorts_varCount Cat ws D).symm
  obtain ⟨-, cap, fcap, ec3⟩ := codesA_cap_inv Cat ws hNf hc3
  have ep3 := (codesA_idPorts_inv Cat ws hp3).2
  have ej3 := (codesA_leaf_inv Cat ws hMt hj3).2
  -- the words of the map
  have w1 := (hx1.trans (Alike.tensor ei1 (ht1'.trans (Alike.tensor ep1 ec1)))).2.1
  have w2 := (hx2.trans (Alike.tensor ei2 (ht2'.trans (Alike.tensor (Alike.refl z2) ej2))))
  have w3 := (hx3.trans (Alike.tensor ec3 (ht3'.trans (Alike.tensor ep3 ej3)))).1
  have huz : uz = WD ++ [P.X.letterOf (M, false)] := by
    have e := w2.1.symm.trans (hx23.1.symm.trans w1)
    simp only [List.cons_append, List.nil_append, List.cons.injEq, true_and] at e
    have e' : uz ++ [P.X.letterOf (M, true)] = (WD ++ [P.X.letterOf (M, false)]) ++ [P.X.letterOf (M, true)] := by
      simpa using e
    exact List.append_cancel_right e'
  have hvz : vz = [P.X.letterOf (N, false)] ++ WD := by
    have e := w2.2.1.symm.trans w3
    simp only [List.cons_append, List.nil_append, List.cons.injEq, true_and] at e
    have e' : vz ++ [P.X.letterOf (M, true)] = ([P.X.letterOf (N, false)] ++ WD) ++ [P.X.letterOf (M, true)] := by
      simpa using e
    exact List.append_cancel_right e'
  refine ⟨z2.cast huz hvz, cup, cap, hz2.alike (alike_cast _ _ _).symm, fcup, fcap, hc1.alike ec1, hc3.alike ec3, ?_⟩
  refine Alike.symm ((alike_compC _ ?_ ((alike_compC _ ?_ ?_).trans hx23.symm)).trans hx.symm)
  · exact (Alike.tensor ei1.symm ((Alike.tensor ep1.symm ec1.symm).trans ht1'.symm)).trans hx1.symm
  · exact (Alike.tensor ei2.symm ((Alike.tensor (alike_cast _ _ _) ej2.symm).trans ht2'.symm)).trans hx2.symm
  · exact (Alike.tensor ec3.symm ((Alike.tensor ep3.symm ej3.symm).trans ht3'.symm)).trans hx3.symm


/-- **The transport past one port codes a part with no prescribed code followed by the reader of the transported
current** beside the port. -/
theorem codesA_transB_inv {q : ℕ × Bool} {K : ℕ} {α : PlusVarKey → Option (Fin d)} {ks : List PlusVarKey}
    {u v : List (Fin P.R.letters)} {x : CodedE Dt u v}
    (h : CodesA (Dt := Dt) (X := P.X) (ws := Cat.plusProgram ws) (Cat.transB ws q K) α ks x) :
    ∃ κ, ks = [κ] ∧ ∃ tb : CodedE Dt u ([P.X.letterOf (Cat.trW (portWordAt (Cat.plusProgram ws) q) K, false)] ++
        (portWordAt (Cat.plusProgram ws) q).map P.X.letterOf), tb.IsFree ∧
      CodesA (Dt := Dt) (X := P.X) (ws := Cat.plusProgram ws) (.table Cat.transLabel
        (Cat.transAddr ws q.1 q.2 (K, false) true, false)
        (Cat.transAddr ws q.1 q.2 (Cat.trW (portWordAt (Cat.plusProgram ws) q) K, false) false, false)) α [] tb ∧
      x.Alike (tb.comp ((rdC (P.X.letterOf (Cat.trW (portWordAt (Cat.plusProgram ws) q) K, false)) (α κ)).tensor
        (idW ((portWordAt (Cat.plusProgram ws) q).map P.X.letterOf)))) := by
  obtain ⟨κ, rfl⟩ : ∃ κ, ks = [κ] := by
    have := h.length
    rcases ks with _ | ⟨κ, _ | _⟩ <;> simp_all [CExpr.varCount, PlusCatalogue.transB]
  refine ⟨κ, rfl, ?_⟩
  unfold PlusCatalogue.transB at h
  rw [show [κ] = [] ++ ([κ] ++ []) from rfl] at h
  obtain ⟨_, _, _, t, r, ht, hr, hx⟩ := h.comp_inv rfl
  obtain ⟨-, e, -, het⟩ := ht.free_inv rfl
  obtain ⟨_, _, _, _, rd, ii, hrd, hii, hr'⟩ := hr.tensor_inv rfl
  obtain ⟨κ', hκ', erd⟩ := hrd.read_inv
  cases hκ'
  have eii := hii.identity_inv.2
  have hR := hr'.trans (Alike.tensor erd eii)
  refine ⟨(free e).cast hx.1.symm hR.1, (IsFree.free e).cast _ _, ht.alike (het.trans (alike_cast _ _ _).symm),
    hx.trans ?_⟩
  exact Alike.comp (het.trans (alike_cast _ _ _).symm) hR


theorem transF_varCount : ∀ (D : List (ℕ × Bool)) (M : ℕ), CExpr.varCount (Cat.transF ws D M) = D.length
  | [], _ => rfl
  | [_], _ => rfl
  | _ :: b :: L, M => by
      show 0 + CExpr.varCount (Cat.transF ws (b :: L) M) + (1 + CExpr.varCount (Cat.idPorts ws (b :: L))) = _
      rw [transF_varCount (b :: L) M, idPorts_varCount]
      simp

theorem transFKeys_length (i : ℕ) (s : Bool) : ∀ (off m : ℕ), (transFKeys i s off m).length = m
  | _, 0 => rfl
  | off, m + 1 => by simp [transFKeys, transFKeys_length i s (off + 1) m]

theorem pws_cons' (q : ℕ × Bool) (L : List (ℕ × Bool)) :
    (Cat.pws ws (q :: L)).map P.X.letterOf =
      (portWordAt (Cat.plusProgram ws) q).map P.X.letterOf ++ (Cat.pws ws L).map P.X.letterOf := by
  simp [PlusCatalogue.pws]

/-- **The structure of the transport past a list of ports after its last reader**: past one port a part with no
prescribed code; past `q :: L` the first port beside the transport past `L`, then a part with no prescribed code
beside `L`. -/
def TFStruct (i : ℕ) (s : Bool) (α : PlusVarKey → Option (Fin d)) (q : ℕ × Bool) (L : List (ℕ × Bool)) (M off : ℕ)
    (z : CodedE Dt ((Cat.pws ws (q :: L)).map P.X.letterOf ++ [P.X.letterOf (M, false)])
      ([P.X.letterOf (Cat.trF ws (q :: L) M, false)] ++ (Cat.pws ws (q :: L)).map P.X.letterOf)) : Prop :=
  (L = [] ∧ z.IsFree ∧ CodesA (Dt := Dt) (X := P.X) (ws := Cat.plusProgram ws) (.table Cat.transLabel
        (Cat.transAddr ws q.1 q.2 (M, false) true, false)
        (Cat.transAddr ws q.1 q.2 (Cat.trW (portWordAt (Cat.plusProgram ws) q) M, false) false, false)) α [] z) ∨
  (L ≠ [] ∧ ∃ (tb : CodedE Dt ((portWordAt (Cat.plusProgram ws) q).map P.X.letterOf ++
      [P.X.letterOf (Cat.trF ws L M, false)])
      ([P.X.letterOf (Cat.trF ws (q :: L) M, false)] ++ (portWordAt (Cat.plusProgram ws) q).map P.X.letterOf))
    (X2 : CodedE Dt ((Cat.pws ws L).map P.X.letterOf ++ [P.X.letterOf (M, false)])
      ([P.X.letterOf (Cat.trF ws L M, false)] ++ (Cat.pws ws L).map P.X.letterOf)),
    tb.IsFree ∧ CodesA (Dt := Dt) (X := P.X) (ws := Cat.plusProgram ws) (.table Cat.transLabel
        (Cat.transAddr ws q.1 q.2 ((Cat.trF ws L M), false) true, false)
        (Cat.transAddr ws q.1 q.2 (Cat.trW (portWordAt (Cat.plusProgram ws) q) (Cat.trF ws L M), false) false, false)) α [] tb ∧
    CodesA (Dt := Dt) (X := P.X) (ws := Cat.plusProgram ws) (Cat.transF ws L M) α
      (transFKeys i s (off + 1) L.length) X2 ∧
    z.Alike ((((idW ((portWordAt (Cat.plusProgram ws) q).map P.X.letterOf)).tensor X2).compC
      (tb.tensor (idW ((Cat.pws ws L).map P.X.letterOf))) (split_h1 _ _ _)).cast (split_h2 _ _ _)
        (split_h3 _ _ _)))


/-- **The transport past a list of ports** codes a map followed by the reader of the current after the first port
beside the ports, the map with the structure `TFStruct`. -/
theorem codesA_transF_inv (i : ℕ) (s : Bool) (α : PlusVarKey → Option (Fin d)) :
    ∀ (L : List (ℕ × Bool)) (q : ℕ × Bool) (M off : ℕ) {u v : List (Fin P.R.letters)} {x : CodedE Dt u v},
      u = (Cat.pws ws (q :: L)).map P.X.letterOf ++ [P.X.letterOf (M, false)] →
      CodesA (Dt := Dt) (X := P.X) (ws := Cat.plusProgram ws) (Cat.transF ws (q :: L) M) α
        (transFKeys i s off (L.length + 1)) x →
      v = [P.X.letterOf (Cat.trF ws (q :: L) M, false)] ++ (Cat.pws ws (q :: L)).map P.X.letterOf ∧
      ∃ z, TFStruct Cat ws i s α q L M off z ∧
        x.Alike (z.comp ((rdC (P.X.letterOf (Cat.trF ws (q :: L) M, false)) (α (.trans i s off))).tensor
          (idW ((Cat.pws ws (q :: L)).map P.X.letterOf))))
  | [], q, M, off, u, v, x, hu, h => by
      obtain ⟨κ, hκ, tb, ftb, ctb, hx⟩ := codesA_transB_inv Cat ws (show CodesA (Dt := Dt) (X := P.X)
        (ws := Cat.plusProgram ws) (Cat.transB ws q M) α [.trans i s off] x from h)
      cases hκ
      have hW : (Cat.pws ws [q]).map P.X.letterOf = (portWordAt (Cat.plusProgram ws) q).map P.X.letterOf := by
        simp [PlusCatalogue.pws]
      have hv := hx.2.1
      refine ⟨hv.trans (by rw [hW]; rfl), tb.cast hu (by rw [hW]; rfl), Or.inl ⟨rfl, ftb.cast _ _, ctb.alike (alike_cast _ _ _).symm⟩, hx.trans ?_⟩
      exact Alike.comp (alike_cast _ _ _).symm (Alike.tensor (Alike.refl _) (alike_idW_of_eq hW.symm))
  | q' :: L', q, M, off, u, v, x, hu, h => by
      have hk : transFKeys i s off ((q' :: L').length + 1) =
          ([] ++ transFKeys i s (off + 1) (q' :: L').length) ++ ([.trans i s off] ++ []) := by
        simp [transFKeys]
      rw [hk] at h
      obtain ⟨_, _, _, t1, t2, h1, h2, hx⟩ := (show CodesA (Dt := Dt) (X := P.X) (ws := Cat.plusProgram ws)
        (.comp (.tensor (.identity q) (Cat.transF ws (q' :: L') M))
          (.tensor (Cat.transB ws q (Cat.trF ws (q' :: L') M)) (Cat.idPorts ws (q' :: L')))) α _ x from h).comp_inv
        (by simp [CExpr.varCount, transF_varCount, transFKeys_length])
      obtain ⟨_, _, uX, vX, iq, X2', hiq, hX2', ht1⟩ := h1.tensor_inv rfl
      obtain ⟨uB, _, _, _, tB, tP, htB, htP, ht2⟩ := h2.tensor_inv rfl
      have eiq := hiq.identity_inv.2
      have etP := (codesA_idPorts_inv Cat ws htP).2
      obtain ⟨κ, hκ, tb', ftb', ctb', htB'⟩ := codesA_transB_inv Cat ws htB
      rw [(List.singleton_inj.mp hκ).symm] at htB'
      have hWD : (Cat.pws ws (q :: q' :: L')).map P.X.letterOf = ((portWordAt (Cat.plusProgram ws) q).map P.X.letterOf) ++ ((Cat.pws ws (q' :: L')).map P.X.letterOf) := pws_cons' Cat ws q (q' :: L')
      -- the words of the transport past the later ports
      have w1 := ht1.trans (Alike.tensor eiq (Alike.refl X2'))
      have huX : uX = ((Cat.pws ws (q' :: L')).map P.X.letterOf) ++ [P.X.letterOf (M, false)] := by
        have e := hx.1.symm.trans (hu.trans (by rw [hWD]))
        rw [w1.1] at e
        simpa using e
      obtain ⟨hvX, -⟩ := codesA_transF_inv i s α L' q' M (off + 1) huX
        (show CodesA (Dt := Dt) (X := P.X) (ws := Cat.plusProgram ws) _ α (transFKeys i s (off + 1) (L'.length + 1)) X2'
          from hX2')
      obtain ⟨X2, hX2⟩ : ∃ X2, X2 = X2'.cast huX hvX := ⟨_, rfl⟩
      have w2 := ht2.trans (Alike.tensor (htB'.trans (Alike.refl _)) etP)
      have hutB : uB = ((portWordAt (Cat.plusProgram ws) q).map P.X.letterOf) ++ [P.X.letterOf (Cat.trF ws (q' :: L') M, false)] := by
        have e := w1.2.1.symm.trans (w2.1)
        rw [hvX] at e
        have e' : (((portWordAt (Cat.plusProgram ws) q).map P.X.letterOf) ++ [P.X.letterOf (Cat.trF ws (q' :: L') M, false)]) ++ ((Cat.pws ws (q' :: L')).map P.X.letterOf) = uB ++ ((Cat.pws ws (q' :: L')).map P.X.letterOf) := by simpa using e
        exact (List.append_cancel_right e').symm
      obtain ⟨tb, htb⟩ : ∃ tb, tb = tb'.cast hutB rfl := ⟨_, rfl⟩
      have hv : v = [P.X.letterOf (Cat.trF ws (q :: q' :: L') M, false)] ++ (Cat.pws ws (q :: q' :: L')).map
          P.X.letterOf := by
        rw [hx.2.1, w2.2.1, hWD, List.append_assoc]
        rfl
      have hz1 : (((portWordAt (Cat.plusProgram ws) q).map P.X.letterOf) ++ ((Cat.pws ws (q' :: L')).map P.X.letterOf)) ++ [P.X.letterOf (M, false)] =
          (Cat.pws ws (q :: q' :: L')).map P.X.letterOf ++ [P.X.letterOf (M, false)] := by rw [hWD]
      have hz2 : [P.X.letterOf (Cat.trF ws (q :: q' :: L') M, false)] ++ (((portWordAt (Cat.plusProgram ws) q).map P.X.letterOf) ++ ((Cat.pws ws (q' :: L')).map P.X.letterOf)) =
          [P.X.letterOf (Cat.trF ws (q :: q' :: L') M, false)] ++ (Cat.pws ws (q :: q' :: L')).map P.X.letterOf := by
        rw [hWD]
      obtain ⟨Z, hZ⟩ : ∃ Z, Z = (((idW ((portWordAt (Cat.plusProgram ws) q).map P.X.letterOf)).tensor X2).compC (tb.tensor (idW ((Cat.pws ws (q' :: L')).map P.X.letterOf))) (split_h1 _ _ _)).cast
        (split_h2 _ _ _) (split_h3 _ _ _) := ⟨_, rfl⟩
      refine ⟨hv, Z.cast hz1 hz2, Or.inr ⟨by simp, tb, X2, htb ▸ ftb'.cast _ _, ctb'.alike (htb ▸ (alike_cast _ _ _).symm),
        hX2'.alike (hX2 ▸ (alike_cast _ _ _).symm), hZ ▸ alike_cast _ _ _⟩, hx.trans ?_⟩
      -- the composite
      have eB : t2.Alike ((tb.tensor (idW ((Cat.pws ws (q' :: L')).map P.X.letterOf))).comp (((rdC (P.X.letterOf (Cat.trF ws (q :: q' :: L') M, false))
          (α (.trans i s off))).tensor (idW ((portWordAt (Cat.plusProgram ws) q).map P.X.letterOf))).tensor (idW ((Cat.pws ws (q' :: L')).map P.X.letterOf)))) :=
        (ht2.trans (Alike.tensor (htB'.trans (Alike.comp (htb ▸ (alike_cast _ _ _).symm) (Alike.refl _))) etP)).trans
          (alike_tensor_comp_id _ _)
      refine (Alike.comp (ht1.trans ((Alike.tensor eiq (hX2 ▸ alike_cast huX hvX X2').symm))) (eB.trans
        (Alike.comp (alike_cast (split_h1 _ _ _) rfl _).symm (Alike.refl _)))).trans ?_
      refine (alike_comp_assoc _ _ _).symm.trans (Alike.comp ?_ ?_)
      · rw [hZ]
        exact ((alike_cast _ _ _).symm.trans (alike_cast _ _ _).symm)
      · exact (alike_tensor_assoc _ _ _).trans (Alike.tensor (Alike.refl _) ((alike_idW_tensor_idW _ _).trans
          (alike_idW_of_eq hWD.symm)))


end SymPlGH.Paper.Section14Composite
