module

public import SymPlGH.Problem.Mixed.MixedBinaryFamilyGeometry

/-!
# Exact mixed binary-network substitution

Each private assignment belongs to the edge occurrence whose
network introduced it. The original ternaries retain their
old arguments. Edge-dependent unit scalars contribute once
per occurrence.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.MixedTriangles.TwoTerminalNetwork

open PlanarHom PlanarHom.TwoTerminal
open scoped Classical BigOperators Matrix

variable {I E R C K : Type} [Fintype I] [Fintype E] [Fintype R] [Fintype C] [Field K]

/-- The common scalar of an independently realized binary table
is multiplied once for each occurrence of that table. -/
theorem signature_smulBinary
    (N : TwoTerminalNetwork I E R) (M : E → Matrix C C K)
    (A : R → (Fin 3 → C) → K) (scale : E → K) :
    N.signature (fun e => scale e • M e) A = (∏ e, scale e) • N.signature M A := by
  ext x y
  simp only [signature,Matrix.smul_apply,smul_eq_mul,Finset.mul_sum,Finset.prod_mul_distrib]
  apply Finset.sum_congr rfl
  intro a _
  rw [mul_assoc]

variable {J F S : E → Type} [∀ e,Fintype (J e)] [∀ e,Fintype (F e)] [∀ e,Fintype (S e)]

omit [Fintype I] [Fintype E] [Fintype R] [Fintype C] [∀ e,Fintype (J e)] in
private theorem substituteBinaryVertex_read (N : TwoTerminalNetwork I E R)
    (x y : C) (old : I → C) (new : (Σ e,J e) → C) (e : E) (v : Bool ⊕ J e) :
    extend x y (Sum.elim old new) (N.substituteBinaryVertex e v) =
      extend (extend x y old (N.binary.src e)) (extend x y old (N.binary.dst e))
        (fun j => new ⟨e,j⟩) v := by
  have keep (v : Bool ⊕ I) :
      extend x y (Sum.elim old new) (Sum.map id Sum.inl v) = extend x y old v := by
    rcases v with b | i
    · cases b <;> rfl
    · rfl
  rcases v with b | j
  · cases b
    · exact keep (N.binary.src e)
    · exact keep (N.binary.dst e)
  · rfl

/-- Every new variable is summed on its own edge and the original
outside two variables remain fixed. -/
theorem signature_substituteBinaryFamily
    (N : TwoTerminalNetwork I E R) (H : ∀ e, TwoTerminalNetwork (J e) (F e) (S e))
    (M : ∀ e,F e → Matrix C C K) (A : R → (Fin 3 → C) → K)
    (B : ∀ e,S e → (Fin 3 → C) → K) :
    (N.substituteBinaryFamily H).signature (fun ef => M ef.1 ef.2)
      (Sum.elim A (fun es => B es.1 es.2)) =
      N.signature (fun e => (H e).signature (M e) (B e)) A := by
  ext x y
  unfold signature
  rw [sum_colorings_sum]
  apply Finset.sum_congr rfl
  intro old _
  let retained := ∏ r, A r (extend x y old ∘ N.ports r)
  let source (e : E) := extend x y old (N.binary.src e)
  let target (e : E) := extend x y old (N.binary.dst e)
  let localTerm (e : E) (a : J e → C) :=
    (∏ f, M e f (extend (source e) (target e) a ((H e).binary.src f))
      (extend (source e) (target e) a ((H e).binary.dst f))) *
    ∏ s, B e s (extend (source e) (target e) a ∘ (H e).ports s)
  have keep (new : (Σ e,J e) → C) (r : R) :
      (extend x y (Sum.elim old new) ∘ (N.substituteBinaryFamily H).ports (.inl r)) =
        extend x y old ∘ N.ports r := by
    funext i
    rcases eq : N.ports r i with b | j
    · cases b <;> simp [substituteBinaryFamily,eq,extend]
    · simp [substituteBinaryFamily,eq,extend]
  have included (new : (Σ e,J e) → C) (es : Σ e,S e) :
      (extend x y (Sum.elim old new) ∘ (N.substituteBinaryFamily H).ports (.inr es)) =
        extend (source es.1) (target es.1) (fun j => new ⟨es.1,j⟩) ∘ (H es.1).ports es.2 := by
    funext i
    exact substituteBinaryVertex_read N x y old new es.1 ((H es.1).ports es.2 i)
  calc
    _ = ∑ new : (Σ e,J e) → C, (∏ e, localTerm e (fun j => new ⟨e,j⟩)) * retained := by
      apply Finset.sum_congr (by ext colour; simp)
      intro new _
      rw [Fintype.prod_sum_type]
      simp only [Sum.elim_inl,Sum.elim_inr,keep,included,Fintype.prod_sigma,localTerm,
        Finset.prod_mul_distrib,retained]
      have edges (e : E) (f : F e) :
          extend x y (Sum.elim old new) ((N.substituteBinaryFamily H).binary.src ⟨e,f⟩) =
              extend (source e) (target e) (fun j => new ⟨e,j⟩) ((H e).binary.src f) ∧
          extend x y (Sum.elim old new) ((N.substituteBinaryFamily H).binary.dst ⟨e,f⟩) =
              extend (source e) (target e) (fun j => new ⟨e,j⟩) ((H e).binary.dst f) :=
        ⟨substituteBinaryVertex_read N x y old new e ((H e).binary.src f),
          substituteBinaryVertex_read N x y old new e ((H e).binary.dst f)⟩
      simp only [(edges _ _).1,(edges _ _).2]
      ac_rfl
    _ = (∑ priv : ∀ e, J e → C, ∏ e, localTerm e (priv e)) * retained := by
      rw [← Finset.sum_mul]
      apply congrArg (· * retained)
      exact Fintype.sum_equiv (Equiv.piCurry (fun _ _ => C)) _ _ (fun _ => rfl)
    _ = _ := by
      rw [← Fintype.prod_sum localTerm]

end SymPlGH.MixedTriangles.TwoTerminalNetwork

namespace SymPlGH.MixedTriangles.PlacedBinaryValue

open PlanarHom PlanarHom.TwoTerminal
open scoped Classical BigOperators Matrix

variable {I E R C K : Type} [Fintype I] [Fintype E] [Fintype R] [Fintype C] [Field K]

/-- A mixed cofacial graph may use any actual cofacial mixed
binary at one of its neutral edges. The expansion keeps
both port colours and every ternary occurrence. -/
theorem of_network_binaryValues
    (neutral : Set (Matrix C C K)) (ternary : Set ((Fin 3 → C) → K))
    (N : TwoTerminalNetwork I E R) (plane : PlanarEdgeGadget N.incidenceGadget)
    (M : E → Matrix C C K) (A : R → (Fin 3 → C) → K)
    (binary : ∀ e, PlacedBinaryValue neutral ternary (M e))
    (triangles : ∀ r, A r ∈ ternary) :
    PlacedBinaryValue neutral ternary (N.signature M A) := by
  choose J F S hJ hF hS H cofacial labels atom scale present permitted read using
    (fun e => (binary e).exists_network)
  let _ : ∀ e, Fintype (J e) := hJ
  let _ : ∀ e, Fintype (F e) := hF
  let _ : ∀ e, Fintype (S e) := hS
  let N' := N.substituteBinaryFamily H
  let A' : R ⊕ (Σ e,S e) → (Fin 3 → C) → K := Sum.elim A (fun es => atom es.1 es.2)
  have placed := PlacedBinaryValue.of_network N' (N.substituteBinaryFamily_planar H plane cofacial)
    (fun ef => labels ef.1 ef.2) A' (fun ef => present ef.1 ef.2)
    (fun r => Sum.rec triangles (fun es => permitted es.1 es.2) r) (∏ e, scale e)
  have actual : M = fun e => (scale e : K) • (H e).signature (labels e) (atom e) := funext read
  change PlacedBinaryValue neutral ternary ((↑(∏ e, scale e) : K) • N'.signature _ _) at placed
  rw [show N'.signature _ _ = _ from N.signature_substituteBinaryFamily H labels A atom] at placed
  rw [actual,N.signature_smulBinary,← Units.coe_prod]
  exact placed

end SymPlGH.MixedTriangles.PlacedBinaryValue
