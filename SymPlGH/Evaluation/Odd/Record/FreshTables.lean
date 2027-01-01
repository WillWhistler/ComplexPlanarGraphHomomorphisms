module

public import SymPlGH.Evaluation.Odd.Record.VerificationInstance

/-!
# The block tables with one block for each fresh key (Section 15)

Theorem 15.20 (the block spinors of the vertices; each block density is the marginal of the
realisable whole density taken by the neutral units), Lemma 15.17 (the coupon of a vertex read at its
pieces with the trivial twist), Lemma 13.27.

The fresh keys of the tree table are a coupon, its labels and a piece at each output (`FreshTreeKey`); those of the cap
table a coupon, its labels and a piece at each input (`FreshCapKey`). The fresh tables have one block for each fresh
key, on the pieces of the key, and one block without sites (`FreshKeyBlock`). The tree table reads the block of the
fresh key at a key with the trivial twist and parity at every output, and the block without sites elsewhere
(`freshBlockTree`); likewise for caps (`freshBlockCap`). The coordinates of a block are given by its coupon and its
pieces (`freshCoeff`).

When the coordinates depend on the pieces only through a map `tw x` keeping them, the block of the coupon with its
labels conjugated by `x` at the fresh key of the moved pieces lies on the moved sites with the same coordinates
(`freshBlockTree_invariant`, `freshBlockCap_invariant`): the fresh tables are invariant under the slot moves.

A fresh key of a verification input, a coupon with its labels and a word of pieces over its outputs (inputs), is the
block of the coupon at the pieces of the word (`freshKeyBlock`); with the tables the same at every available support,
the fresh block of every fresh key lies on the word of the key (`freshTables_sites`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation} (R : RecordDatum L) (p : ℕ)

/-- **The fresh keys of the tree table**: a coupon, its labels and a piece at each output. -/
abbrev FreshTreeKey := Σ k : Fin R.signature.coupons, (Fin 6 → R.Perms) × (Fin (R.signature.output k).length → Fin p)

/-- **The fresh keys of the cap table**: a coupon, its labels and a piece at each input. -/
abbrev FreshCapKey := Σ k : Fin R.signature.coupons, (Fin 6 → R.Perms) × (Fin (R.signature.input k).length → Fin p)

/-- **The blocks of the fresh tables**: one for each fresh key and one block without sites. -/
abbrev FreshKeyBlock := Option (FreshTreeKey R p ⊕ FreshCapKey R p)

/-- The numbering of the blocks of the fresh tables. -/
def freshEquiv : FreshKeyBlock R p ≃ Fin (Fintype.card (FreshKeyBlock R p)) := Fintype.equivFin _

variable {R p}
/-- The keys with a piece at every entry, the trivial twist and parity zero. -/
def freshKeysOf {m : ℕ} (P : Fin m → Fin p) : Fin m → Option (Fin p × R.Perms × ZMod 2) := fun j => some (P j, 1, 0)

/-- The fresh keys of a placement determine the placement. -/
theorem freshKeysOf_injective {m : ℕ} : Function.Injective (freshKeysOf (R := R) (p := p) (m := m)) := by
  intro P P' h
  funext j
  have e := congrFun h j
  simp only [freshKeysOf, Option.some.injEq, Prod.mk.injEq] at e
  exact e.1

open Classical in
/-- **The tree table of the fresh blocks**: the block of the fresh key at a key with a piece, the trivial twist and
parity zero at every output; the block without sites at the other keys. -/
def freshBlockTree (k : Fin R.signature.coupons) (lab : Fin 6 → R.Perms)
    (o : Fin (R.signature.output k).length → Option (Fin p × R.Perms × ZMod 2)) :
    Fin (Fintype.card (FreshKeyBlock R p)) :=
  if h : ∃ P, o = freshKeysOf P then freshEquiv R p (some (.inl ⟨k, lab, h.choose⟩)) else freshEquiv R p none

open Classical in
/-- **The cap table of the fresh blocks.** -/
def freshBlockCap (k : Fin R.signature.coupons) (lab : Fin 6 → R.Perms)
    (o : Fin (R.signature.input k).length → Option (Fin p × R.Perms × ZMod 2)) :
    Fin (Fintype.card (FreshKeyBlock R p)) :=
  if h : ∃ P, o = freshKeysOf P then freshEquiv R p (some (.inr ⟨k, lab, h.choose⟩)) else freshEquiv R p none

/-- The tree block of a fresh key is the fresh block of the coupon, its labels and its output placement. -/
theorem freshBlockTree_fresh (k : Fin R.signature.coupons) (lab : Fin 6 → R.Perms)
    (P : Fin (R.signature.output k).length → Fin p) :
    freshBlockTree k lab (freshKeysOf P) = freshEquiv R p (some (.inl ⟨k, lab, P⟩)) := by
  unfold freshBlockTree
  split
  · next h => rw [← freshKeysOf_injective h.choose_spec]
  · next h => exact absurd ⟨P, rfl⟩ h

/-- The cap block of a fresh key is the fresh block of the coupon, its labels and its input placement. -/
theorem freshBlockCap_fresh (k : Fin R.signature.coupons) (lab : Fin 6 → R.Perms)
    (P : Fin (R.signature.input k).length → Fin p) :
    freshBlockCap k lab (freshKeysOf P) = freshEquiv R p (some (.inr ⟨k, lab, P⟩)) := by
  unfold freshBlockCap
  split
  · next h => rw [← freshKeysOf_injective h.choose_spec]
  · next h => exact absurd ⟨P, rfl⟩ h

/-- The pieces of a block of the fresh tables: those of its key; none for the block without sites. -/
def freshSites : FreshKeyBlock R p → List (Fin p)
  | none => []
  | some (.inl ⟨_, _, P⟩) => List.ofFn P
  | some (.inr ⟨_, _, P⟩) => List.ofFn P


section Keys

variable {base : Fin p → Fin R.letters}
/-- The length of the word of a fresh key is the number of outputs (inputs) of its coupon. -/
theorem length_sites_eq {w : List (Fin R.letters)} {U : List (Fin p)} (hU : U.map base = w) :
    w.length = U.length := by
  rw [← hU, List.length_map]

/-- **The block of a fresh key**: the coupon with its labels at the pieces of the word of the key. -/
def freshKeyBlock : FreshKeyOf R base → FreshKeyBlock R p
  | .inl ⟨k, lab, U⟩ => some (.inl ⟨k, lab, fun j => U.1.get (Fin.cast (length_sites_eq U.2.2) j)⟩)
  | .inr ⟨k, lab, U⟩ => some (.inr ⟨k, lab, fun j => U.1.get (Fin.cast (length_sites_eq U.2.2) j)⟩)


/-- The list of the entries of `U` at the cast indices is `U`. -/
theorem ofFn_get_cast {α : Type} {n : ℕ} (U : List α) (h : n = U.length) :
    List.ofFn (fun j : Fin n => U.get (Fin.cast h j)) = U := by
  apply List.ext_getElem (by simp [h])
  intro i h1 h2
  simp

/-- The block of a fresh key lies on the word of the key. -/
theorem freshSites_freshKeyBlock : ∀ q : FreshKeyOf R base, freshSites (freshKeyBlock q) = q.sites
  | .inl ⟨_, _, U⟩ => ofFn_get_cast U.1 _
  | .inr ⟨_, _, U⟩ => ofFn_get_cast U.1 _

/-- The keys of the pieces of a word over the outputs (inputs) of a coupon, with the trivial twist and parity zero,
are the fresh keys of the pieces. -/
theorem keys_eq_freshKeysOf {m : ℕ} (U : List (Fin p)) (h : m = U.length) :
    (fun j : Fin m => (U[j.val]?).map fun q => (q, (1 : R.Perms), (0 : ZMod 2))) =
      freshKeysOf (R := R) (fun j => U.get (Fin.cast h j)) := by
  funext j
  have hj : j.val < U.length := h ▸ j.2
  simp [freshKeysOf, List.getElem?_eq_getElem hj]

/-- **The fresh tables are read at a fresh key at its block**, at every support. -/
theorem freshBlockOf_freshTables {A : Set (R.Reg → L.K)} (z : A) (q : FreshKeyOf R base) :
    freshBlockOf (A := A) (fun k lab _ o => freshBlockTree k lab o) (fun k lab _ o => freshBlockCap k lab o) z q =
      freshEquiv R p (freshKeyBlock q) := by
  rcases q with ⟨k, lab, U⟩ | ⟨k, lab, U⟩
  · show freshBlockTree k lab _ = _
    rw [keys_eq_freshKeysOf U.1 (length_sites_eq U.2.2), freshBlockTree_fresh]
    rfl
  · show freshBlockCap k lab _ = _
    rw [keys_eq_freshKeysOf U.1 (length_sites_eq U.2.2), freshBlockCap_fresh]
    rfl

/-- **The fresh block of a fresh key lies on the word of the key** for the fresh tables, at every support. -/
theorem freshTables_sites {A : Set (R.Reg → L.K)} (z : A) (q : FreshKeyOf R base) :
    freshSites ((freshEquiv R p).symm
      (freshBlockOf (A := A) (fun k lab _ o => freshBlockTree k lab o) (fun k lab _ o => freshBlockCap k lab o) z q)) =
      q.sites := by
  rw [freshBlockOf_freshTables, Equiv.symm_apply_apply, freshSites_freshKeyBlock]

end Keys

end SymPlGH.Evaluation.Odd.Record
