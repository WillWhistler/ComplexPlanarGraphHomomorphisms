module

public import SymPlGH.Paper.Section14RecordPlusEntryBridgePairs

/-!
# The sites of a comparison as a stream (Lemma 14.37)

The sites of a pair of compressed expressions (`pairSites`) concatenate along composites and tensor products
(`catSites`), with the sources of the second arm shifted past the public variables of the first. The concatenation is
associative with a unit (`catSites_assoc`, `catSites_nil`). Away from the special pairs it is also the sites of a
composite or a tensor product whose public expression expands, whether or not the two expressions are equal
(`pairSites_comp_of`, `pairSites_tensor_of`): the sites kept as they are split along the arms.

The sites are read off a flat stream of entries (`SiteEntry`): a public variable with its forced label, or a private
variable with the distance back to its source among the public entries before it. The reading (`decodeSites`) turns
concatenation of streams into concatenation of sites (`decodeSites_append`) on well-formed streams (`SiteWF`). The
stream of the sites of one pair lists its public variables before its private ones (`encodeSites`), and it reads
back as those sites when every source lies among the public variables (`decodeSites_encodeSites`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Evaluation.Odd.Record
open SymPlGH.Record.Direct (CExpr CompressedExpansion OExpr WordProgram)

variable {d : ℕ}

/-! ## The concatenation of sites -/

@[simp] theorem shiftSrc_zero (src : List (Option ℕ)) : shiftSrc 0 src = src := by
  simp [shiftSrc]

theorem shiftSrc_shiftSrc (a b : ℕ) (src : List (Option ℕ)) : shiftSrc a (shiftSrc b src) = shiftSrc (a + b) src := by
  simp only [shiftSrc, List.map_map]
  refine List.map_congr_left fun o _ => ?_
  cases o <;> simp [Nat.add_assoc, Nat.add_comm b a]

theorem shiftSrc_append (k : ℕ) (a b : List (Option ℕ)) : shiftSrc k (a ++ b) = shiftSrc k a ++ shiftSrc k b := by
  simp [shiftSrc]

@[simp] theorem catSites_nil (a : List (Option ℕ) × List (Option (Fin d))) : catSites a ([], []) = a := by
  simp [catSites, shiftSrc]

@[simp] theorem nil_catSites (a : List (Option ℕ) × List (Option (Fin d))) : catSites ([], []) a = a := by
  simp [catSites]

theorem catSites_assoc (a b c : List (Option ℕ) × List (Option (Fin d))) :
    catSites (catSites a b) c = catSites a (catSites b c) := by
  simp only [catSites, List.append_assoc, shiftSrc_append, shiftSrc_shiftSrc, List.length_append, Nat.add_comm]

/-! ## The sites of a composite and of a tensor product -/

section Pairs

variable {n : ℕ} {S : CouponSignature n} (X : CompressedExpansion S) (ws : WordProgram)
  (isSpecial : CExpr S → CExpr S → Prop)
  (special : CExpr S → CExpr S → List (Option ℕ) × List (Option (Fin d)))

theorem length_vars_comp {f g : CExpr S} {E : Σ u v, OExpr S u v} {ps : List ℕ}
    (h : CExpr.expandVars X ws (.comp f g) = some (E, ps)) :
    (CExpr.vars X ws (.comp f g)).length = (CExpr.vars X ws f).length + (CExpr.vars X ws g).length := by
  simp only [CExpr.expandVars] at h
  split at h
  · rename_i u v e pf v' w e' pg hf hg
    split_ifs at h with hv
    simp only [CExpr.vars, CExpr.expandVars, hf, hg, dif_pos hv, Option.map_some, Option.getD_some,
      List.length_append, List.length_map]
  · cases h

theorem length_vars_tensor {f g : CExpr S} {E : Σ u v, OExpr S u v} {ps : List ℕ}
    (h : CExpr.expandVars X ws (.tensor f g) = some (E, ps)) :
    (CExpr.vars X ws (.tensor f g)).length = (CExpr.vars X ws f).length + (CExpr.vars X ws g).length := by
  simp only [CExpr.expandVars] at h
  split at h
  · rename_i u v e pf u' v' e' pg hf hg
    simp only [CExpr.vars, CExpr.expandVars, hf, hg, Option.map_some, Option.getD_some,
      List.length_append, List.length_map]
  · cases h

theorem refl_catSites (a b : ℕ) :
    catSites (((List.range a).map some : List (Option ℕ)), (List.replicate a none : List (Option (Fin d))))
        ((List.range b).map some, List.replicate b none) =
      ((List.range (a + b)).map some, List.replicate (a + b) none) := by
  simp only [catSites, List.length_replicate, shiftSrc, List.map_map, List.replicate_add]
  rw [List.range_add, List.map_append, List.map_map]
  congr 2
  refine List.map_congr_left fun x _ => ?_
  simp [Nat.add_comm]

/-- **The sites of a composite split along its arms** when the pair is not special and the public composite
expands. -/
theorem pairSites_comp_of {f g f' g' : CExpr S} (hs : ¬ isSpecial (.comp f g) (.comp f' g'))
    {E : Σ u v, OExpr S u v} {ps : List ℕ} (hE : CExpr.expandVars X ws (.comp f g) = some (E, ps)) :
    pairSites X ws isSpecial special (.comp f g) (.comp f' g') =
      catSites (pairSites X ws isSpecial special f f') (pairSites X ws isSpecial special g g') := by
  by_cases he : CExpr.comp f g = CExpr.comp f' g'
  · obtain ⟨rfl, rfl⟩ := CExpr.comp.inj he
    rw [pairSites_eq, pairSites_eq, pairSites_eq]
    simp only [reflSrc, reflForced]
    rw [length_vars_comp X ws hE, refl_catSites]
  · conv_lhs => unfold pairSites
    rw [if_neg he, if_neg hs]

/-- **The sites of a tensor product split along its arms** when the pair is not special and the public product
expands. -/
theorem pairSites_tensor_of {f g f' g' : CExpr S} (hs : ¬ isSpecial (.tensor f g) (.tensor f' g'))
    {E : Σ u v, OExpr S u v} {ps : List ℕ} (hE : CExpr.expandVars X ws (.tensor f g) = some (E, ps)) :
    pairSites X ws isSpecial special (.tensor f g) (.tensor f' g') =
      catSites (pairSites X ws isSpecial special f f') (pairSites X ws isSpecial special g g') := by
  by_cases he : CExpr.tensor f g = CExpr.tensor f' g'
  · obtain ⟨rfl, rfl⟩ := CExpr.tensor.inj he
    rw [pairSites_eq, pairSites_eq, pairSites_eq]
    simp only [reflSrc, reflForced]
    rw [length_vars_tensor X ws hE, refl_catSites]
  · conv_lhs => unfold pairSites
    rw [if_neg he, if_neg hs]

end Pairs

/-! ## Streams of sites -/

/-- **An entry of a stream of sites**: a public variable with its forced label, or a private variable with the
distance back to its source among the public entries before it (none at an added variable). -/
inductive SiteEntry (d : ℕ)
  | pub (forced : Option (Fin d))
  | priv (back : Option ℕ)
  deriving DecidableEq

/-- The sources of the private entries of a stream, after `k` public entries. -/
def decodeSrc : ℕ → List (SiteEntry d) → List (Option ℕ)
  | _, [] => []
  | k, .pub _ :: s => decodeSrc (k + 1) s
  | k, .priv none :: s => none :: decodeSrc k s
  | k, .priv (some b) :: s => some (k - b) :: decodeSrc k s

/-- The forced labels of the public entries of a stream. -/
def decodeForced : List (SiteEntry d) → List (Option (Fin d))
  | [] => []
  | .pub f :: s => f :: decodeForced s
  | .priv _ :: s => decodeForced s

/-- **The sites read off a stream.** -/
def decodeSites (s : List (SiteEntry d)) : List (Option ℕ) × List (Option (Fin d)) := (decodeSrc 0 s, decodeForced s)

/-- A stream is well formed after `k` public entries: every source lies among the public entries before it, counted
from `k` on. -/
def SiteWF : ℕ → List (SiteEntry d) → Prop
  | _, [] => True
  | k, .pub _ :: s => SiteWF (k + 1) s
  | k, .priv none :: s => SiteWF k s
  | k, .priv (some b) :: s => 1 ≤ b ∧ b ≤ k ∧ SiteWF k s

theorem siteWF_mono : ∀ (s : List (SiteEntry d)) {k k' : ℕ}, k ≤ k' → SiteWF k s → SiteWF k' s
  | [], _, _, _, _ => trivial
  | .pub _ :: s, _, _, h, w => siteWF_mono s (by omega) w
  | .priv none :: s, _, _, h, w => siteWF_mono s h w
  | .priv (some _) :: s, _, _, h, w => ⟨w.1, by have := w.2.1; omega, siteWF_mono s h w.2.2⟩

theorem decodeSrc_shift : ∀ (s : List (SiteEntry d)) (k j : ℕ), SiteWF k s →
    decodeSrc (j + k) s = shiftSrc j (decodeSrc k s)
  | [], _, _, _ => rfl
  | .pub _ :: s, k, j, w => by
      simp only [decodeSrc]
      rw [show j + k + 1 = j + (k + 1) by omega]
      exact decodeSrc_shift s (k + 1) j w
  | .priv none :: s, k, j, w => by
      simp only [decodeSrc, shiftSrc, List.map_cons, Option.map_none]
      exact congrArg _ (decodeSrc_shift s k j w)
  | .priv (some b) :: s, k, j, w => by
      simp only [decodeSrc, shiftSrc, List.map_cons, Option.map_some]
      have hb := w.2.1
      refine congrArg₂ _ (by rw [show j + k - b = k - b + j by omega]) ?_
      exact decodeSrc_shift s k j w.2.2

theorem length_decodeForced_append (s t : List (SiteEntry d)) :
    decodeForced (s ++ t) = decodeForced s ++ decodeForced t := by
  induction s with
  | nil => rfl
  | cons e s ih => cases e <;> simp [decodeForced, ih]

theorem decodeSrc_append : ∀ (s t : List (SiteEntry d)) (k : ℕ), SiteWF 0 t →
    decodeSrc k (s ++ t) = decodeSrc k s ++ shiftSrc (k + (decodeForced s).length) (decodeSrc 0 t)
  | [], t, k, w => by
      simp only [List.nil_append, decodeSrc, decodeForced, List.length_nil, Nat.add_zero, List.nil_append]
      have := decodeSrc_shift t 0 k w
      simpa using this
  | .pub _ :: s, t, k, w => by
      simp only [List.cons_append, decodeSrc, decodeForced, List.length_cons]
      rw [decodeSrc_append s t (k + 1) w]
      congr 2
      omega
  | .priv none :: s, t, k, w => by
      simp only [List.cons_append, decodeSrc, decodeForced, List.cons_append]
      rw [decodeSrc_append s t k w]
  | .priv (some b) :: s, t, k, w => by
      simp only [List.cons_append, decodeSrc, decodeForced, List.cons_append]
      rw [decodeSrc_append s t k w]

/-- **Concatenated streams read as concatenated sites**, the second well formed. -/
theorem decodeSites_append (s t : List (SiteEntry d)) (w : SiteWF 0 t) :
    decodeSites (s ++ t) = catSites (decodeSites s) (decodeSites t) := by
  simp only [decodeSites, catSites, decodeSrc_append s t 0 w, Nat.zero_add, length_decodeForced_append]

theorem siteWF_append : ∀ (s t : List (SiteEntry d)) (k : ℕ), SiteWF k s → SiteWF 0 t → SiteWF k (s ++ t)
  | [], t, k, _, w => siteWF_mono t (Nat.zero_le k) w
  | .pub _ :: s, t, k, ws, w => siteWF_append s t (k + 1) ws w
  | .priv none :: s, t, k, ws, w => siteWF_append s t k ws w
  | .priv (some _) :: s, t, k, ws, w => ⟨ws.1, ws.2.1, siteWF_append s t k ws.2.2 w⟩

/-- **The stream of the sites of one pair**: its public variables, then its private ones with the distances back to
their sources. -/
def encodeSites (p : List (Option ℕ) × List (Option (Fin d))) : List (SiteEntry d) :=
  p.2.map SiteEntry.pub ++ p.1.map fun o => SiteEntry.priv (o.map fun i => p.2.length - i)

/-- The sources of a pair lie among its public variables. -/
def SrcBelow (p : List (Option ℕ) × List (Option (Fin d))) : Prop := ∀ o ∈ p.1, ∀ i ∈ o, i < p.2.length

theorem decodeSrc_privs (N : ℕ) : ∀ (src : List (Option ℕ)), (∀ o ∈ src, ∀ i ∈ o, i < N) →
    decodeSrc N (src.map fun o => SiteEntry.priv (d := d) (o.map fun i => N - i)) = src
  | [], _ => rfl
  | none :: src, h => by
      simp only [List.map_cons, Option.map_none, decodeSrc]
      exact congrArg _ (decodeSrc_privs N src fun o ho => h o (List.mem_cons_of_mem _ ho))
  | some i :: src, h => by
      have hi := h (some i) (List.mem_cons_self) i rfl
      simp only [List.map_cons, Option.map_some, decodeSrc]
      rw [show N - (N - i) = i by omega]
      exact congrArg _ (decodeSrc_privs N src fun o ho => h o (List.mem_cons_of_mem _ ho))

theorem decodeSrc_pubs (fs : List (Option (Fin d))) (k : ℕ) (t : List (SiteEntry d)) :
    decodeSrc k (fs.map SiteEntry.pub ++ t) = decodeSrc (k + fs.length) t := by
  induction fs generalizing k with
  | nil => rfl
  | cons f fs ih =>
      simp only [List.map_cons, List.cons_append, decodeSrc, List.length_cons]
      rw [ih]
      congr 1
      omega

theorem decodeForced_pubs (fs : List (Option (Fin d))) (src : List (Option ℕ)) (N : ℕ) :
    decodeForced (fs.map SiteEntry.pub ++ src.map fun o => SiteEntry.priv (o.map fun i => N - i)) = fs := by
  induction fs with
  | nil =>
      induction src with
      | nil => rfl
      | cons o src ih => simpa [decodeForced] using ih
  | cons f fs ih => simp [decodeForced, ih]

/-- **The stream of a pair reads back as the pair**, its sources among its public variables. -/
theorem decodeSites_encodeSites (p : List (Option ℕ) × List (Option (Fin d))) (h : SrcBelow p) :
    decodeSites (encodeSites p) = p := by
  obtain ⟨src, fs⟩ := p
  simp only [decodeSites, encodeSites]
  rw [decodeSrc_pubs, Nat.zero_add, decodeSrc_privs _ src h, decodeForced_pubs]

/-- The stream of a pair is well formed, its sources among its public variables. -/
theorem siteWF_encodeSites (p : List (Option ℕ) × List (Option (Fin d))) (h : SrcBelow p) :
    SiteWF 0 (encodeSites p) := by
  obtain ⟨src, fs⟩ := p
  simp only [encodeSites]
  have key : ∀ (fs' : List (Option (Fin d))) (k : ℕ), k + fs'.length = fs.length →
      SiteWF k (fs'.map SiteEntry.pub ++ src.map fun o => SiteEntry.priv (o.map fun i => fs.length - i)) := by
    intro fs'
    induction fs' with
    | nil =>
        intro k hk
        simp only [List.length_nil, Nat.add_zero] at hk
        subst hk
        induction src with
        | nil => trivial
        | cons o src ih =>
            cases o with
            | none => exact ih (fun o ho => h o (List.mem_cons_of_mem _ ho))
            | some i =>
                have hi : i < fs.length := h (some i) (List.mem_cons_self) i rfl
                exact ⟨by simp; omega, by simp, ih (fun o ho => h o (List.mem_cons_of_mem _ ho))⟩
    | cons f fs' ih =>
        intro k hk
        exact ih (k + 1) (by simp at hk; omega)
  exact key fs 0 (by simp)

end SymPlGH.Paper.Section14Record
