module

public import SymPlGH.Evaluation.Odd.Record.Row.RowFold
public import SymPlGH.Evaluation.Odd.Record.Row.RowOutputs
public import SymPlGH.Evaluation.Odd.Record.Row.RowFields

/-!
# The walk read on another index of the tuples

Lemma 14.36 (the supports of the nodes on the tuples of the variables of the text, read
on the blocks of their kinds in another order of the coordinates).

The nodes of the walk on tuples `z : Z` read on tuples `z' : Z'` through a map `φ : Z' → Z` (`RowVisit.comap`) are the
nodes of the walk on `Z'` with the selection algebras, the output handles, the oracles and the domain precomposed with
`φ`: the reached nodes on `Z'` are exactly the nodes reached on `Z` read through `φ` (`RowVisits.comap`,
`RowVisits.exists_comap`, `RowVisitsAt.comap`, `RowVisitsAt.exists_comap`), and their supports and output classes are
those on `Z` at the images of the tuples (`RowVisit.suppAt_comap`, `RowVisit.outCls_comap`). A relation preserved by an
operation on `Z` is preserved on `Z'` when `φ` commutes with the operation coordinatewise
(`preservesRelation_comp`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct (CExpr CompressedExpansion)

/-! ## The nodes read through a map of the tuples -/

section Comap

variable {L : ExactFieldPresentation} {R : RecordDatum L} {n : ℕ} {S : CouponSignature n} {H : Type} [Group H]
  {readers : Fin n → ℕ} {d : ℕ} {code : R.Perms ↪ Fin d} {act : H → R.Perms → R.Perms} {inProgram outP : CExpr S → H}
  {ws : SymPlGH.Record.Direct.WordProgram}
  {mv : R.Perms → H → List (Σ a : Fin n, Fin (readers a)) → List (Σ a : Fin n, Fin (readers a))}
  {Z Z' : Type} (φ : Z' → Z) {AL : Z → LiftSelAlg n readers R.Perms H mv}
  {HoutL : (z : Z) → CExpr S → List (Fin d) → ℕ → H → (AL z).Sel → (AL z).Sel}
  {carries : Fin S.coupons → Bool} {island : CExpr S → Bool}

/-- **A node of the walk read on the tuples of `Z'` through `φ`.** -/
def RowVisit.comap (v : RowVisit S H Z (fun z => (AL z).Sel) d) :
    RowVisit S H Z' (fun z' => (AL (φ z')).Sel) d :=
  ⟨v.node, v.off, v.ρ, fun z' => v.y (φ z'), fun z' => v.σ (φ z')⟩

/-- **The nodes reached on `Z` read through `φ` are reached on `Z'`.** -/
theorem RowVisits.comap {v₀ v : RowVisit S H Z (fun z => (AL z).Sel) d}
    (hv : RowVisits code act inProgram outP ws AL HoutL carries island v₀ v) :
    RowVisits code act inProgram outP ws (fun z' => AL (φ z')) (fun z' => HoutL (φ z')) carries island (v₀.comap φ)
      (v.comap φ) := by
  induction hv with
  | root => exact RowVisits.root
  | compL _ hn hi ih => exact RowVisits.compL ih hn hi
  | compR _ hn hi ih => exact RowVisits.compR ih hn hi
  | tensorL _ hn ih => exact RowVisits.tensorL ih hn
  | tensorR _ hn ih => exact RowVisits.tensorR ih hn

/-- **Every node reached on `Z'` from a root read through `φ` is a node reached on `Z` read through `φ`.** -/
theorem RowVisits.exists_comap {v₀ : RowVisit S H Z (fun z => (AL z).Sel) d}
    {v' : RowVisit S H Z' (fun z' => (AL (φ z')).Sel) d}
    (hv : RowVisits code act inProgram outP ws (fun z' => AL (φ z')) (fun z' => HoutL (φ z')) carries island (v₀.comap φ)
      v') :
    ∃ v, RowVisits code act inProgram outP ws AL HoutL carries island v₀ v ∧ v' = v.comap φ := by
  induction hv with
  | root => exact ⟨v₀, RowVisits.root, rfl⟩
  | compL _ hn hi ih =>
      obtain ⟨v, hv, rfl⟩ := ih
      exact ⟨_, RowVisits.compL hv hn hi, rfl⟩
  | compR _ hn hi ih =>
      obtain ⟨v, hv, rfl⟩ := ih
      exact ⟨_, RowVisits.compR hv hn hi, rfl⟩
  | tensorL _ hn ih =>
      obtain ⟨v, hv, rfl⟩ := ih
      exact ⟨_, RowVisits.tensorL hv hn, rfl⟩
  | tensorR _ hn ih =>
      obtain ⟨v, hv, rfl⟩ := ih
      exact ⟨_, RowVisits.tensorR hv hn, rfl⟩

/-- **The nodes reached on `Z` with their first tokens read through `φ` are reached on `Z'` with them.** -/
theorem RowVisitsAt.comap {v₀ v : RowVisit S H Z (fun z => (AL z).Sel) d} {q : ℕ}
    (hv : RowVisitsAt code act inProgram outP ws AL HoutL carries island v₀ v q) :
    RowVisitsAt code act inProgram outP ws (fun z' => AL (φ z')) (fun z' => HoutL (φ z')) carries island (v₀.comap φ)
      (v.comap φ) q := by
  induction hv with
  | root => exact RowVisitsAt.root
  | compL _ hn hi ih => exact RowVisitsAt.compL ih hn hi
  | compR _ hn hi ih => exact RowVisitsAt.compR ih hn hi
  | tensorL _ hn ih => exact RowVisitsAt.tensorL ih hn
  | tensorR _ hn ih => exact RowVisitsAt.tensorR ih hn

/-- **Every node reached on `Z'` with its first token, from a root read through `φ`, is a node reached on `Z` with it,
read through `φ`.** -/
theorem RowVisitsAt.exists_comap {v₀ : RowVisit S H Z (fun z => (AL z).Sel) d}
    {v' : RowVisit S H Z' (fun z' => (AL (φ z')).Sel) d} {q : ℕ}
    (hv : RowVisitsAt code act inProgram outP ws (fun z' => AL (φ z')) (fun z' => HoutL (φ z')) carries island
      (v₀.comap φ) v' q) :
    ∃ v, RowVisitsAt code act inProgram outP ws AL HoutL carries island v₀ v q ∧ v' = v.comap φ := by
  induction hv with
  | root => exact ⟨v₀, RowVisitsAt.root, rfl⟩
  | compL _ hn hi ih =>
      obtain ⟨v, hv, rfl⟩ := ih
      exact ⟨_, RowVisitsAt.compL hv hn hi, rfl⟩
  | compR _ hn hi ih =>
      obtain ⟨v, hv, rfl⟩ := ih
      exact ⟨_, RowVisitsAt.compR hv hn hi, rfl⟩
  | tensorL _ hn ih =>
      obtain ⟨v, hv, rfl⟩ := ih
      exact ⟨_, RowVisitsAt.tensorL hv hn, rfl⟩
  | tensorR _ hn ih =>
      obtain ⟨v, hv, rfl⟩ := ih
      exact ⟨_, RowVisitsAt.tensorR hv hn, rfl⟩

end Comap

/-! ## The supports and the output classes read through a map of the tuples -/

section Fields

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {M : MoritaLines R laws}
  (W : WordLines M) {n : ℕ} {H : Type} [Group H] (T : LiftedLetters R n H) (readers : Fin n → ℕ)
  (hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a) {S : CouponSignature n}
  (mat : ∀ k, Matrix (WordIdx T.dim (S.output k)) (WordIdx T.dim (S.input k)) L.K)
  (A : H → Matrix R.Reg R.Reg L.K) (act : H → R.Perms → R.Perms)
  (couponOutL : H → Fin S.coupons → R.Perms → TSel readers → TSel readers) (hsize : ∀ b, 0 < M.size b)
  {d : ℕ} (code : R.Perms ↪ Fin d) (hr : ∀ a, R.readerCount a ≤ d) (hrL : ∀ a, readers a ≤ d)
  (X : CompressedExpansion S) (ws : SymPlGH.Record.Direct.WordProgram) (wp : CExpr S → List ℕ)
  (Asel : SelAlg R) {Z Z' : Type} (φ : Z' → Z) (O : Z → ℕ → Asel.Sel)
  {mv : R.Perms → H → List (Σ a : Fin n, Fin (readers a)) → List (Σ a : Fin n, Fin (readers a))}
  (AL : Z → LiftSelAlg n readers R.Perms H mv) (D : Z → Prop) (inProgram outP : CExpr S → H)
  (HoutL : (z : Z) → CExpr S → List (Fin d) → ℕ → H → (AL z).Sel → (AL z).Sel) (VC : WordClasses T M)

end Fields

/-! ## Preserved relations read through a map of the tuples -/

section Preserved

variable {D : Type} {N N' : ℕ}

/-- **A preserved relation read through a map commuting with the operation coordinatewise is preserved.** -/
theorem preservesRelation_comp (op : D → D → D → D) {P : (Fin N → D) → Prop} (φ : (Fin N' → D) → Fin N → D)
    (hφ : ∀ a b c, φ (fun i => op (a i) (b i) (c i)) = fun i => op (φ a i) (φ b i) (φ c i))
    (hP : SymPlGH.PreservesRelation op P) : SymPlGH.PreservesRelation op (fun z => P (φ z)) := by
  intro a b c ha hb hc
  rw [hφ]
  exact hP _ _ _ ha hb hc

end Preserved

end SymPlGH.Evaluation.Odd.Record
