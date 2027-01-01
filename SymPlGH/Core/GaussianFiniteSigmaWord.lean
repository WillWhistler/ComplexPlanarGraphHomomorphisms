module

public import SymPlGH.Core.GaussianPortMajorLexOrder
public import SymPlGH.Encoding.FiniteSigmaEnumeration

/-!
# The finite sigma order is the row-major flattened word

This is an order theorem for a finite dependent family of finite
ordinals. It has no Gaussian hypotheses: `finSigmaFinEquiv` enumerates
the sigma type in exactly the order obtained by flattening each row's
numeric ordinal list.
-/

@[expose] public section

namespace SymPlGH.Core.Gaussian

open SymPlGH.Encoding

private theorem sigmaPortList_pairwise_rank
    (n : ℕ) (width : Fin n → ℕ) :
    (sigmaPortList n width).Pairwise
      (fun first second =>
        (finSigmaFinEquiv first).val <
          (finSigmaFinEquiv second).val) := by
  unfold sigmaPortList
  simp only [List.sigma]
  rw [List.pairwise_flatMap]
  constructor
  · intro port _
    rw [List.pairwise_map, List.pairwise_ofFn]
    intro i j hij
    exact (finSigmaFinEquiv_rank_lt_iff width
      port port i j).mpr (Or.inr ⟨rfl, hij⟩)
  · rw [List.pairwise_ofFn]
    intro first second hlt firstMode hfirst secondMode hsecond
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hfirst
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hsecond
    exact (finSigmaFinEquiv_rank_lt_iff width
      first second i j).mpr (Or.inl hlt)

/-- The row-major list of dependent `(port, mode)` pairs is exactly
the inverse `finSigmaFinEquiv` enumeration of their numeric ranks. -/
theorem sigmaPortList_eq_ofFn_finSigmaFinEquiv_symm
    (n : ℕ) (width : Fin n → ℕ) :
    sigmaPortList n width =
      List.ofFn (fun i : Fin (∑ port : Fin n, width port) =>
        finSigmaFinEquiv.symm i) := by
  let positions := sigmaPortList n width
  have hlength : positions.length =
      ∑ port : Fin n, width port :=
    sigmaPortList_length n width
  let rank : Fin (∑ port : Fin n, width port) →
      Fin (∑ port : Fin n, width port) :=
    fun i => finSigmaFinEquiv
      (positions.get (Fin.cast hlength.symm i))
  have hstrict : StrictMono rank := by
    intro i j hij
    have hpair := (sigmaPortList_pairwise_rank n width).rel_get_of_lt
      (Fin.cast_strictMono hlength.symm hij)
    exact hpair
  have hrank : rank = id := hstrict.eq_id
  have hget (i : Fin (∑ port : Fin n, width port)) :
      positions.get (Fin.cast hlength.symm i) =
        finSigmaFinEquiv.symm i := by
    apply finSigmaFinEquiv.injective
    simpa [rank] using congrFun hrank i
  calc
    positions = List.ofFn positions.get := (List.ofFn_get positions).symm
    _ = List.ofFn (fun i : Fin (∑ port : Fin n, width port) =>
          positions.get (Fin.cast hlength.symm i)) :=
      List.ofFn_congr hlength positions.get
    _ = List.ofFn (fun i : Fin (∑ port : Fin n, width port) =>
          finSigmaFinEquiv.symm i) := by
      congr 1
      funext i
      exact hget i

/-- Mapping a dependent finite sigma function across its canonical
numeric order gives the same list as flattening its port rows. -/
theorem ofFn_finSigmaFinEquiv_symm_eq_flatten
    {n : ℕ} (width : Fin n → ℕ)
    {α : Type} (f : (Σ port : Fin n, Fin (width port)) → α) :
    List.ofFn (fun i : Fin (∑ port : Fin n, width port) =>
      f (finSigmaFinEquiv.symm i)) =
      (List.ofFn fun port : Fin n =>
        List.ofFn fun mode : Fin (width port) =>
          f ⟨port, mode⟩).flatten := by
  rw [← map_sigmaPortList_eq_flatten width f]
  rw [sigmaPortList_eq_ofFn_finSigmaFinEquiv_symm]
  simp [List.map_ofFn, Function.comp_def]

end SymPlGH.Core.Gaussian
