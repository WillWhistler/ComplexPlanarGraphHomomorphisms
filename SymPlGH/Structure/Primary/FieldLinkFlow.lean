module

public import SymPlGH.Structure.Primary.FieldLinkConnect
public import SymPlGH.Structure.Primary.NetworkFlow
public import Mathlib.Data.ZMod.Basic

/-!
# Residues of the half-edges of a field network

See Lemma 10.3: at each other row, in order from the leaves to the root, the
transfer to its parent is chosen to give that row its required residue, and the terminal absorbs the
total. Here the transfers are carried by the half-edges: on the graph of old vertices and
midpoints joined by the half-edges, every demand at the midpoints, at the private old
vertices and at all ports but the last is the divergence of a flow (`exists_halfFlow`), the
last port being the sink. Connectedness of the field network makes every vertex reach it.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Structure.Primary

open scoped Classical BigOperators

namespace FieldNetwork

variable {n : ℕ} (N : FieldNetwork n)

/-- The source of a half-edge in the residue graph: its midpoint. -/
def flowSrc (h : N.H) : (Fin n ⊕ N.V) ⊕ N.M := .inr (N.mid h)

/-- The target of a half-edge in the residue graph: its old vertex. -/
def flowDst (h : N.H) : (Fin n ⊕ N.V) ⊕ N.M := .inl (N.halfEnd h)

/-- Midpoints sharing an old vertex are joined. -/
theorem shareOld_reach (μ μ' : N.M) (hs : N.ShareOld μ μ') :
    Relation.ReflTransGen (Joined N.flowSrc N.flowDst) (.inr μ) (.inr μ') := by
  obtain ⟨h, h', rfl, rfl, e⟩ := hs
  refine Relation.ReflTransGen.tail (Relation.ReflTransGen.single ⟨h, .inl ⟨rfl, rfl⟩⟩) ?_
  exact ⟨h', .inr ⟨rfl, by simp [flowDst, e]⟩⟩

/-- Reachability along the joined half-edges of a field network is symmetric. -/
theorem reach_symm {a b : (Fin n ⊕ N.V) ⊕ N.M}
    (h : Relation.ReflTransGen (Joined N.flowSrc N.flowDst) a b) :
    Relation.ReflTransGen (Joined N.flowSrc N.flowDst) b a := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ step ih =>
      obtain ⟨d, hd⟩ := step
      exact Relation.ReflTransGen.head ⟨d, hd.symm⟩ ih

/-- Any two midpoints are joined. -/
theorem midpoints_reach (connected : ∀ μ μ', Relation.EqvGen N.ShareOld μ μ') (μ μ' : N.M) :
    Relation.ReflTransGen (Joined N.flowSrc N.flowDst) (.inr μ) (.inr μ') := by
  induction connected μ μ' with
  | rel u v huv => exact N.shareOld_reach u v huv
  | refl => exact Relation.ReflTransGen.refl
  | symm u v _ ih => exact N.reach_symm ih
  | trans u v w _ _ ih1 ih2 => exact ih1.trans ih2

/-- **Residues on the half-edges.** In a connected field network in which every old vertex
has a half-edge, every demand off the last port is the divergence of a flow on the
half-edges. -/
theorem exists_halfFlow {R : Type} [AddCommGroup R] (connected : ∀ μ μ', Relation.EqvGen N.ShareOld μ μ')
    (incident : ∀ w : Fin n ⊕ N.V, ∃ h, N.halfEnd h = w) (last : Fin n)
    (demand : (Fin n ⊕ N.V) ⊕ N.M → R) :
    ∃ f : N.H → R, ∀ w, w ≠ .inl (.inl last) →
      divergence N.flowSrc N.flowDst f w = demand w := by
  obtain ⟨h0, h0e⟩ := incident (.inl last)
  have toSink (μ : N.M) : Relation.ReflTransGen (Joined N.flowSrc N.flowDst) (.inr μ) (.inl (.inl last)) :=
    (N.midpoints_reach connected μ (N.mid h0)).tail ⟨h0, .inl ⟨rfl, by simp [flowDst, h0e]⟩⟩
  have reach (w : (Fin n ⊕ N.V) ⊕ N.M) : ∃ z ∈ ({.inl (.inl last)} : Finset _),
      Relation.ReflTransGen (Joined N.flowSrc N.flowDst) w z := by
    refine ⟨_, Finset.mem_singleton_self _, ?_⟩
    rcases w with w | μ
    · obtain ⟨h, hw⟩ := incident w
      exact Relation.ReflTransGen.head ⟨h, .inr ⟨rfl, by simp [flowDst, hw]⟩⟩ (toSink (N.mid h))
    · exact toSink μ
  obtain ⟨f, hf⟩ := exists_flow N.flowSrc N.flowDst demand _ _ rfl reach
  exact ⟨f, fun w hw => hf w (by simpa using hw)⟩

end FieldNetwork

end SymPlGH.Structure.Primary
