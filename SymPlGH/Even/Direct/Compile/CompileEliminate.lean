module

public import SymPlGH.Even.Direct.Compile.CompilePlanarSteps

/-!
# The closed expression of a plane network

Lemmas 14.23 and 14.34: starting from nodes whose rows are the vertex
rows of a planar labelled map and whose states represent the node tensors of a network of value `Z`,
as many steps of the greedy elimination as there are ribbons leave no ribbon, and the tensor product
of the remaining nodes is a closed expression of value `Z` (`closeNodes_eliminate`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {n : ℕ} {S : CouponSignature n} {dim : Fin n → ℕ} {K : Type} [CommRing K]
  {mat : ∀ k, Matrix (WordIdx dim (S.output k)) (WordIdx dim (S.input k)) K}
  {X : CompressedExpansion S} {ws : WordProgram} {D : ℕ → ℕ} {addr : ℕ → ℕ} {e0 : ℕ}

/-- Capping a loop leaves the row `R`. -/
theorem capLoop_fst {e : ℕ} {b : Bool} {x : List (ℕ × Bool) × CExpr S} {R : List (ℕ × Bool)}
    (adjacent : x.1.rotate (x.1.idxOf (e,b)) = (e,b) :: (e,!b) :: R) : (capLoop e0 addr e b x).1 = R := by
  simp [capLoop, rotK_fst, adjacent]

/-- **The elimination removes every ribbon of a plane network.** -/
theorem netState_eliminate (turns : GenuineTurns dim mat X D) (empty : ws.word e0 = []) :
    ∀ (k : ℕ) (nodes : List (List (ℕ × Bool) × CExpr S)) (Rs : List ℕ) (Z : K), Rs.length = k →
      NetState dim mat X ws D addr nodes Rs Z → PlanarRows (nodes.map Prod.fst) →
      NetState dim mat X ws D addr (eliminate e0 addr k nodes) [] Z
  | 0, nodes, Rs, Z, hk, h, _ => by
    rw [List.length_eq_zero_iff] at hk
    subst hk
    exact h
  | k + 1, nodes, Rs, Z, hk, h, plane => by
    rw [eliminate]
    have nd : (nodes.flatMap Prod.fst).Nodup := h.ports.nodup_iff.mpr (nodup_bothEnds h.nodup)
    unfold elimStep
    cases hf : fuseSplit nodes with
    | some q =>
      obtain ⟨p,x,y,rest⟩ := q
      have eRs := fuseSplit_ribbon h hf
      refine netState_eliminate turns empty k _ (Rs.erase p.1) Z ?_ (h.fuse turns empty hf) ?_
      · rw [List.length_erase_of_mem eRs, hk]; rfl
      · obtain ⟨_,hp,hq⟩ := fuseSplit_spec hf
        have fst := fuseNodes_fst (e0 := e0) (addr := addr) (S := S) (x := x) (y := y) (e := p.1) (b := p.2) hp hq
        simp only [List.map_cons, fst]
        exact plane.fuse hf
    | none =>
      cases hc : capSplit nodes with
      | some q =>
        obtain ⟨p,x,rest⟩ := q
        have eRs := capSplit_ribbon h hc
        obtain ⟨_,hp,adj⟩ := capSplit_spec hc
        obtain ⟨R,hR⟩ := rotate_of_adjacentIn hp adj
        refine netState_eliminate turns empty k _ (Rs.erase p.1) Z ?_ (h.cap turns empty hc) ?_
        · rw [List.length_erase_of_mem eRs, hk]; rfl
        · simp only [List.map_cons, capLoop_fst (e0 := e0) (addr := addr) (e := p.1) (b := p.2) hR]
          exact plane.cap hc hR
      | none =>
        exfalso
        have empty' := plane.progress nd hf hc
        have := h.ports
        rw [empty'] at this
        have bnil : bothEnds Rs = [] := (List.Perm.nil_eq this).symm
        cases Rs with
        | nil => simp at hk
        | cons e Rs => simp [bothEnds] at bnil

/-- **The closed expression of a plane network** (Section 14): after as many steps as
there are ribbons, the tensor product of the nodes denotes the value. -/
theorem closeNodes_eliminate (turns : GenuineTurns dim mat X D) (empty : ws.word e0 = [])
    {nodes : List (List (ℕ × Bool) × CExpr S)} {Rs : List ℕ} {Z : K}
    (h : NetState dim mat X ws D addr nodes Rs Z) (plane : PlanarRows (nodes.map Prod.fst)) :
    WDenotes dim mat X ws (closeNodes e0 (eliminate e0 addr Rs.length nodes)) [] [] fun _ _ => Z :=
  (netState_eliminate turns empty Rs.length nodes Rs Z rfl h plane).close empty

end SymPlGH.Record.Direct
