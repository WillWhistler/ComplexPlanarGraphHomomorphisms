module

public import SymPlGH.Paper.Section14PlusSideChainBlock

/-!
# The transports past ports commute with the left action (proof of Lemma 14.36, with Lemma 14.43)

Under the hypotheses of the chain of a side, the expression coded by the transport of a bank current past a list of
ports commutes with the left action, the transport keeps the permutation of its words, and so does its part before the
last reader (`tf_props`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Record
  SymPlGH.Evaluation.Odd.Record SymPlGH.Paper.Section14Record.CodedE

attribute [local instance] Classical.propDecidable
attribute [local instance] PTData.grp

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram) (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature)
  {d : ℕ} {Dt : PTData P.R.signature d}

/-- A table of the transport coded with no key commutes with the left action and keeps the permutation of its words. -/
theorem table_props {listOne : Fin d} {dimE : ℕ → ℕ} {i : ℕ} (hH : RotSideHyps Cat ws leg Dt listOne dimE i)
    {q : ℕ × Bool} {K : ℕ} (hK : Cat.bank K) {α : PlusVarKey → Option (Fin d)} {u v : List (Fin P.R.letters)}
    {z : CodedE Dt u v}
    (h : CodesA (Dt := Dt) (X := P.X) (ws := Cat.plusProgram ws) (.table Cat.transLabel
        (Cat.transAddr ws q.1 q.2 (K, false) true, false)
        (Cat.transAddr ws q.1 q.2 (Cat.trW (portWordAt (Cat.plusProgram ws) q) K, false) false, false)) α [] z) :
    z.LC ∧ wordPerm Dt.σ u = wordPerm Dt.σ v := by
  obtain ⟨-, e, he, hz⟩ := h.free_inv rfl
  exact ⟨LC_of_free hz (hH.trans_leftComm q K u v e [] hK he), hH.trans_perm q K u v e [] hK he⟩

/-- **The transport past a list of ports commutes with the left action and keeps the permutation of its words**, and
so does its part before the last reader. -/
theorem tf_props {listOne : Fin d} {dimE : ℕ → ℕ} {i : ℕ} (hH : RotSideHyps Cat ws leg Dt listOne dimE i)
    (hcl : Cat.BankClosed) (i' : ℕ) (s : Bool) (α : PlusVarKey → Option (Fin d)) :
    ∀ (L : List (ℕ × Bool)) (q : ℕ × Bool) (M off : ℕ) {u v : List (Fin P.R.letters)} {x : CodedE Dt u v},
      Cat.bank M → u = (Cat.pws ws (q :: L)).map P.X.letterOf ++ [P.X.letterOf (M, false)] →
      CodesA (Dt := Dt) (X := P.X) (ws := Cat.plusProgram ws) (Cat.transF ws (q :: L) M) α
        (transFKeys i' s off (L.length + 1)) x →
      x.LC ∧ wordPerm Dt.σ ((Cat.pws ws (q :: L)).map P.X.letterOf ++ [P.X.letterOf (M, false)]) =
        wordPerm Dt.σ ([P.X.letterOf (Cat.trF ws (q :: L) M, false)] ++ (Cat.pws ws (q :: L)).map P.X.letterOf) ∧
      ∀ z, TFStruct (Dt := Dt) Cat ws i' s α q L M off z → z.LC
  | L, q, M, off, u, v, x, hM, hu, h => by
      obtain ⟨hv, z, hz, hx⟩ := codesA_transF_inv Cat ws i' s α L q M off hu h
      have hzLC : ∀ z, TFStruct (Dt := Dt) Cat ws i' s α q L M off z → z.LC ∧
          wordPerm Dt.σ ((Cat.pws ws (q :: L)).map P.X.letterOf ++ [P.X.letterOf (M, false)]) =
            wordPerm Dt.σ ([P.X.letterOf (Cat.trF ws (q :: L) M, false)] ++ (Cat.pws ws (q :: L)).map P.X.letterOf) := by
        intro z hz
        rcases hz with ⟨rfl, -, cz⟩ | ⟨hL, tb, X2, -, ctb, cX2, hz⟩
        · exact table_props Cat ws leg hH hM cz
        · obtain ⟨q', L', rfl⟩ : ∃ q' L', L = q' :: L' := List.exists_cons_of_ne_nil hL
          have hK := Cat.bank_trF (ws := ws) hcl (q' :: L') M hM
          obtain ⟨tLC, tperm⟩ := table_props Cat ws leg hH hK ctb
          obtain ⟨xLC, xperm, -⟩ := tf_props hH hcl i' s α L' q' M (off + 1) hM rfl
            (show CodesA (Dt := Dt) (X := P.X) (ws := Cat.plusProgram ws) _ α (transFKeys i' s (off + 1)
              (L'.length + 1)) X2 from cX2)
          refine ⟨LC.of_alike hz.symm (LC.of_alike (alike_cast _ _ _).symm (LC.comp
            (LC.tensor hH.bimod xperm (LC.idW _) xLC) (LC.of_alike (alike_cast _ _ _).symm
              (LC.tensor hH.bimod rfl tLC (LC.idW _))))), ?_⟩
          rw [pws_cons' Cat ws q (q' :: L')]
          simp only [wordPerm_append] at tperm xperm ⊢
          have tperm' : wordPerm Dt.σ [P.X.letterOf (Cat.trF ws (q' :: L') M, false)] *
              wordPerm Dt.σ ((portWordAt (Cat.plusProgram ws) q).map P.X.letterOf) =
              wordPerm Dt.σ ((portWordAt (Cat.plusProgram ws) q).map P.X.letterOf) *
                wordPerm Dt.σ [P.X.letterOf (Cat.trF ws (q :: q' :: L') M, false)] := tperm
          rw [← mul_assoc, xperm, mul_assoc, tperm', ← mul_assoc]
      obtain ⟨zLC, zperm⟩ := hzLC z hz
      exact ⟨LC.of_alike hx.symm (LC.comp zLC (LC.tensor hH.bimod rfl (LC.rdC hH.bimod _ _) (LC.idW _))), zperm,
        fun z hz => (hzLC z hz).1⟩


/-- **The head of the transport with its current legs bent**: the reader after the first port moves to the dual
current before the bent map. -/
theorem T_head {listOne : Fin d} {dimE : ℕ → ℕ} {i : ℕ} (hH : RotSideHyps Cat ws leg Dt listOne dimE i)
    (hcl : Cat.BankClosed) (i' : ℕ) (s : Bool) (α : PlusVarKey → Option (Fin d)) (L : List (ℕ × Bool))
    (q : ℕ × Bool) (M off : ℕ) (hM : Cat.bank M) {u v : List (Fin P.R.letters)} {x : CodedE Dt u v}
    (h : CodesA (Dt := Dt) (X := P.X) (ws := Cat.plusProgram ws)
      (Section14Record.bendE Cat ws (q :: L) (Cat.trF ws (q :: L) M) M (Cat.transF ws (q :: L) M)) α
        (transFKeys i' s off (L.length + 1)) x) :
    ∃ (z : CodedE Dt ((Cat.pws ws (q :: L)).map P.X.letterOf ++ [P.X.letterOf (M, false)])
        ([P.X.letterOf (Cat.trF ws (q :: L) M, false)] ++ (Cat.pws ws (q :: L)).map P.X.letterOf))
      (cup : CodedE Dt [] [P.X.letterOf (M, false), P.X.letterOf (M, true)])
      (cap : CodedE Dt [P.X.letterOf (Cat.trF ws (q :: L) M, true), P.X.letterOf (Cat.trF ws (q :: L) M, false)] []),
      TFStruct Cat ws i' s α q L M off z ∧
      CodesA (Dt := Dt) (X := P.X) (ws := Cat.plusProgram ws) (.cup (Cat.leafAddr ws (M, false), false)) α [] cup ∧
      CodesA (Dt := Dt) (X := P.X) (ws := Cat.plusProgram ws)
        (.cap (Cat.leafAddr ws (Cat.trF ws (q :: L) M, false), false)) α [] cap ∧
      x.Alike (((rdC (P.X.letterOf (Cat.trF ws (q :: L) M, true)) (α (.trans i' s off))).tensor
        (idW ((Cat.pws ws (q :: L)).map P.X.letterOf ++ []))).comp
        (bendC (P.X.letterOf (Cat.trF ws (q :: L) M, false)) (P.X.letterOf (Cat.trF ws (q :: L) M, true))
          (P.X.letterOf (M, false)) (P.X.letterOf (M, true)) ((Cat.pws ws (q :: L)).map P.X.letterOf) z cup cap)) := by
  have hN := Cat.bank_trF (ws := ws) hcl (q :: L) M hM
  have hNf := (hcl [] _ hN).2
  have hNt : (Cat.trF ws (q :: L) M, true) ∈ Cat.letters := by simpa using Cat.letters_dual _ hNf
  have hMf := (hcl [] M hM).2
  have hMt : (M, true) ∈ Cat.letters := by simpa using Cat.letters_dual _ hMf
  obtain ⟨zf, cup, cap, hzf, fcup, -, ccup, ccap, hx⟩ := codesA_bendE_inv Cat ws hNt hNf hMt hMf
    (by rw [transFKeys_length, transF_varCount]; rfl) h
  obtain ⟨-, z, hz, hzf'⟩ := codesA_transF_inv Cat ws i' s α L q M off rfl hzf
  obtain ⟨-, zperm, zLC⟩ := tf_props Cat ws leg hH hcl i' s α L q M off hM rfl hzf
  obtain ⟨-, e, he, hcupe⟩ := ccup.free_inv rfl
  have cupLC : cup.LC := LC_of_free hcupe (hH.cup_leftComm M hM _ _ e [] he)
  have hcp : wordPerm Dt.σ ([] : List (Fin P.R.letters)) =
      wordPerm Dt.σ [P.X.letterOf (M, false), P.X.letterOf (M, true)] := (hH.cup_perm M hM).symm
  have hZ : (bendTop (P.X.letterOf (Cat.trF ws (q :: L) M, false)) (P.X.letterOf (M, false)) (P.X.letterOf (M, true))
      ((Cat.pws ws (q :: L)).map P.X.letterOf) z cup).LC :=
    LC.comp (LC.tensor hH.bimod hcp (LC.idW _) cupLC)
      (LC.of_alike (alike_cast _ _ _).symm (LC.tensor hH.bimod rfl (zLC z hz) (LC.idW _)))
  have hperm : wordPerm Dt.σ ((Cat.pws ws (q :: L)).map P.X.letterOf ++ []) =
      wordPerm Dt.σ (([P.X.letterOf (Cat.trF ws (q :: L) M, false)] ++ (Cat.pws ws (q :: L)).map P.X.letterOf) ++
        [P.X.letterOf (M, true)]) := by
    rw [wordPerm_append _ _ [P.X.letterOf (M, true)], ← zperm]
    have hc1 := hH.cup_perm M hM
    simp only [wordPerm_cons, wordPerm_nil, one_mul] at hc1
    simp only [wordPerm_append, wordPerm_cons, wordPerm_nil, one_mul, List.append_nil]
    rw [← mul_assoc, hc1, one_mul]
  refine ⟨z, cup, cap, hz, ccup, ccap, hx.trans ?_⟩
  refine (alike_bendC_congr _ _ _ _ rfl hzf' (Alike.refl _) (Alike.refl _)).trans ?_
  exact alike_bendC_read _ _ _ _ _ hH.bimod z cup cap _
    (mate_alike Cat ws (hH.mate _ hN) hNt hNf α ccap (.trans i' s off)) hZ hperm


/-- **The snake of a listed current is the identity** (the genuine cup and cap, `PieceHyps`, read over the data). -/
theorem snake_alike {listOne : Fin d} {dimE : ℕ → ℕ} {i : ℕ} (hH : RotSideHyps Cat ws leg Dt listOne dimE i)
    {K : ℕ} (hKf : (K, false) ∈ Cat.letters)
    {cup : CodedE Dt [] [P.X.letterOf (K, false), P.X.letterOf (K, true)]}
    (ccup : CodesA (Dt := Dt) (X := P.X) (ws := Cat.plusProgram ws) (.cup (Cat.leafAddr ws (K, false), false))
      (fun _ => none) [] cup)
    {cap : CodedE Dt [P.X.letterOf (K, true), P.X.letterOf (K, false)] []}
    (ccap : CodesA (Dt := Dt) (X := P.X) (ws := Cat.plusProgram ws) (.cap (Cat.leafAddr ws (K, false), false))
      (fun _ => none) [] cap) :
    ((cup.tensor (idW [P.X.letterOf (K, false)])).comp ((idW [P.X.letterOf (K, false)]).tensor cap)).Alike
      (idW (Dt := Dt) [P.X.letterOf (K, false)]) := by
  have hc : CodesA (Dt := Dt) (X := P.X) (ws := Cat.plusProgram ws)
      (.comp (.tensor (Cat.cupPorts ws [(Cat.leafAddr ws (K, false), false)])
          (Cat.idPorts ws [(Cat.leafAddr ws (K, false), false)]))
        (.tensor (Cat.idPorts ws [(Cat.leafAddr ws (K, false), false)])
          (Cat.capPorts ws [(Cat.leafAddr ws (K, false), false)]))) (fun _ => none) (([] ++ []) ++ ([] ++ []))
      ((cup.tensor (idW [P.X.letterOf (K, false)])).comp ((idW [P.X.letterOf (K, false)]).tensor cap)) :=
    (ccup.tensor (codesA_leaf_mk Cat ws hKf _)).comp ((codesA_leaf_mk Cat ws hKf _).tensor ccap)
  obtain ⟨e, ⟨ps, he⟩, hx⟩ := codesA_none_free hc
  obtain ⟨huv, hv⟩ := value_snakePorts hH.pieces [(Cat.leafAddr ws (K, false), false)] he
  have hv' : Expr.value Dt.dim Dt.mat e = Expr.value Dt.dim Dt.mat (Expr.id _) :=
    hH.val e (Expr.id _) (eq_of_heq hv)
  exact hx.trans ((alike_free e (Expr.id _) rfl rfl (heq_of_eq hv')).trans (Alike.refl _))


/-- **The port law**: the bent table of a port is the block of the port at the valuation with no code. -/
theorem port_law {listOne : Fin d} {dimE : ℕ → ℕ} {i : ℕ} (hH : RotSideHyps Cat ws leg Dt listOne dimE i)
    (hcl : Cat.BankClosed) {s : Bool} {ji ja : ℕ} {c c' : Letter} {k k' : Fin P.R.signature.coupons}
    {q : ℕ × Bool} {K : ℕ} (hK : Cat.bank K) (hk : Cat.inclusion s c = some k) (hk' : Cat.inclusionAdj s c' = some k')
    (hc : Cat.wl c = [(Cat.trW (portWordAt (Cat.plusProgram ws) q) K, true)]) (hc' : Cat.wl c' = [(K, true)])
    {tb : CodedE Dt ((portWordAt (Cat.plusProgram ws) q).map P.X.letterOf ++ [P.X.letterOf (K, false)])
      ([P.X.letterOf (Cat.trW (portWordAt (Cat.plusProgram ws) q) K, false)] ++
        (portWordAt (Cat.plusProgram ws) q).map P.X.letterOf)}
    (ctb : CodesA (Dt := Dt) (X := P.X) (ws := Cat.plusProgram ws) (.table Cat.transLabel
      (Cat.transAddr ws q.1 q.2 (K, false) true, false)
      (Cat.transAddr ws q.1 q.2 (Cat.trW (portWordAt (Cat.plusProgram ws) q) K, false) false, false))
        (fun _ => none) [] tb)
    {cupK : CodedE Dt [] [P.X.letterOf (K, false), P.X.letterOf (K, true)]}
    (ccup : CodesA (Dt := Dt) (X := P.X) (ws := Cat.plusProgram ws) (.cup (Cat.leafAddr ws (K, false), false))
      (fun _ => none) [] cupK)
    {capN : CodedE Dt [P.X.letterOf (Cat.trW (portWordAt (Cat.plusProgram ws) q) K, true),
      P.X.letterOf (Cat.trW (portWordAt (Cat.plusProgram ws) q) K, false)] []}
    (ccap : CodesA (Dt := Dt) (X := P.X) (ws := Cat.plusProgram ws)
      (.cap (Cat.leafAddr ws (Cat.trW (portWordAt (Cat.plusProgram ws) q) K, false), false)) (fun _ => none) [] capN)
    {κ ι ι' : PlusVarKey} {u₀ v₀ : List (Fin P.R.letters)} {y₀ : CodedE Dt u₀ v₀}
    (hy₀ : CodesA (Dt := Dt) (X := P.X) (ws := Cat.plusProgram ws) (rotBlockE Cat ws s
      (occPiece Cat ws leg i ji k (Cat.wl c) (colourPair Cat s))
      (occPiece Cat ws leg i ja k' (colourPair Cat s) (Cat.wl c')) q) (fun _ => none) [κ, ι, ι'] y₀) :
    (bendC (P.X.letterOf (Cat.trW (portWordAt (Cat.plusProgram ws) q) K, false))
      (P.X.letterOf (Cat.trW (portWordAt (Cat.plusProgram ws) q) K, true)) (P.X.letterOf (K, false))
      (P.X.letterOf (K, true)) ((portWordAt (Cat.plusProgram ws) q).map P.X.letterOf) tb cupK capN).Alike y₀ := by
  have hA := (hcl (portWordAt (Cat.plusProgram ws) q) _ hK).1
  have hAf := (hcl [] _ hA).2
  have hAt : (Cat.trW (portWordAt (Cat.plusProgram ws) q) K, true) ∈ Cat.letters := by
    simpa using Cat.letters_dual _ hAf
  have hKf := (hcl [] K hK).2
  have hKt : (K, true) ∈ Cat.letters := by simpa using Cat.letters_dual _ hKf
  have hW : (Cat.pws ws [q]).map P.X.letterOf = (portWordAt (Cat.plusProgram ws) q).map P.X.letterOf := by
    simp [PlusCatalogue.pws]
  have hz := codesA_transB_mk Cat ws (K := K) κ ctb
  have hx0 := codesA_bendE_mk Cat ws (D := [q]) hAt hKt (hz.alike (alike_cast (by rw [hW]) (by rw [hW]) _).symm)
    ccup ccap
  obtain ⟨eT, ⟨psT, heT⟩, hxT⟩ := codesA_none_free hx0
  obtain ⟨eB, ⟨psB, heB⟩, hyB⟩ := codesA_none_free hy₀
  obtain ⟨hu, hv, hval⟩ := hH.port s ji ja c c' k k' q _ K hk hk' hc hc' hK rfl _ _ _ _ eT eB psT psB heT heB
  subst hu hv
  have hv' := hH.val eT eB (eq_of_heq hval)
  refine Alike.trans ?_ (hxT.trans ((alike_free eT eB rfl rfl (heq_of_eq hv')).trans hyB.symm))
  refine alike_bendC_congr _ _ _ _ hW.symm ?_ (Alike.refl _) (Alike.refl _)
  refine Alike.trans ?_ (alike_cast _ _ _).symm
  exact (alike_comp_idW_right tb).symm.trans (Alike.comp (Alike.refl _)
    ((alike_idW_tensor_idW _ _).symm.trans (Alike.tensor (rdC_none_alike _).symm (Alike.refl _))))


end SymPlGH.Paper.Section14Composite
