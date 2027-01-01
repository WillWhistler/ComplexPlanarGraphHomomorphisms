module

public import SymPlGH.Paper.Section14RecordPlusEntryIslandSites

/-!
# The island sites at the inclusion of a detached tree (Section 14.10; Lemma 14.37)

The expansion of a detached tree starts with the inclusion of its bank wire, a local tensor with its legs of a forced
coupon, and the island core starts with the closure table. The island sites of the pair are the sites of the inclusion
against the closure (no private source, the forced list of its local tensor) followed by the island sites of the rest of
the expansion against the rest of the island core, their sources shifted past the variables of the inclusion
(`islandSites_cons_forced`, `islandSites_detached`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Evaluation.Odd.Record
open SymPlGH.Record.Direct (CExpr WordProgram Word Letter)

section Generic

variable {n : ℕ} {S : CouponSignature n} {d : ℕ}

theorem readoutUnits_shift (fc : Fin S.coupons → Bool) (k : ℕ) :
    ∀ (off : ℕ) (U : List (WrapUnit S)),
      readoutUnits fc (off + k) U = (readoutUnits fc off U).map fun p => (p.1 + k, p.2)
  | _, [] => rfl
  | off, u :: U => by
      have ih := readoutUnits_shift fc k (off + u.nVars) U
      have e : off + k + u.nVars = off + u.nVars + k := by omega
      simp only [readoutUnits, e, ih, List.map_append]
      cases fc u.1 <;> simp

theorem outPos_shift (off k : ℕ) (u : WrapUnit S) (o : ℕ) :
    outPos (off + k) u o = (outPos off u o).map (· + k) := by
  unfold outPos
  split_ifs <;> simp only [Option.map_some, Option.map_none, Option.some.injEq]
  omega

theorem decoderSrc_shift (k : ℕ) (ru : Option (ℕ × WrapUnit S)) (m : ℕ) :
    decoderSrc (ru.map fun p => (p.1 + k, p.2)) m = shiftSrc k (decoderSrc ru m) := by
  cases ru with
  | none => simp [decoderSrc, shiftSrc, List.map_replicate]
  | some p =>
      obtain ⟨off, u⟩ := p
      simp only [Option.map_some, decoderSrc, shiftSrc, List.map_cons, List.map_map, Option.map_some]
      refine List.cons_eq_cons.mpr ⟨by congr 1; omega, ?_⟩
      refine List.map_congr_left fun o _ => ?_
      simp only [Function.comp_apply]
      exact outPos_shift off k u o

theorem unitsForced_cons (fc : Fin S.coupons → Bool) (c₁ : Fin d) (u : WrapUnit S) (U : List (WrapUnit S)) :
    unitsForced fc c₁ (u :: U) = unitsForced fc c₁ [u] ++ unitsForced fc c₁ U := by
  simp [unitsForced]

theorem length_unitsForced_single (fc : Fin S.coupons → Bool) (c₁ : Fin d) (u : WrapUnit S) :
    (unitsForced fc c₁ [u]).length = u.nVars := by
  simp [unitsForced, WrapUnit.nVars]
  omega

/-- **The island sites behind a forced local tensor**: when the local tensors of `c` are a forced one `u` followed by
those of `r`, and the decoders of `c'` are those of `r'`, the island sites of `c, c'` are the sites of `u` (no private
source, its forced list) followed by the island sites of `r, r'`. -/
theorem islandSites_cons_forced (fc : Fin S.coupons → Bool) (c₁ : Fin d) {c c' r r' : CExpr S} {u : WrapUnit S}
    (hw : wrapUnits c = u :: wrapUnits r) (hfc : fc u.1 = true) (hd : decoderUnits c' = decoderUnits r') :
    islandSites fc c₁ c c' = catSites ([], unitsForced fc c₁ [u]) (islandSites fc c₁ r r') := by
  have hR : readoutUnits fc 0 (wrapUnits c) =
      (readoutUnits fc 0 (wrapUnits r)).map fun p => (p.1 + u.nVars, p.2) := by
    have e := readoutUnits_shift fc u.nVars 0 (wrapUnits r)
    rw [Nat.zero_add] at e
    rw [hw, ← e]
    simp only [readoutUnits, hfc, ↓reduceIte, List.nil_append, Nat.zero_add]
  unfold islandSites catSites
  simp only [hR, hd, List.nil_append, length_unitsForced_single]
  refine Prod.ext ?_ ?_
  · simp only [shiftSrc, List.map_flatMap]
    refine List.flatMap_congr fun dm _ => ?_
    rw [List.getElem?_map, decoderSrc_shift]
    rfl
  · simp only
    rw [hw, unitsForced_cons]

theorem decoderUnits_comp_table (l : ℕ) (a b : ℕ × Bool) (g : CExpr S) :
    decoderUnits (.comp (.table l a b) g) = decoderUnits g := by
  simp [decoderUnits]

end Generic

section Detached

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram)

theorem isLegChain_readsAt (lg : ℕ → Letter → CExpr P.R.signature) (hlg : ∀ o a, legPiece (lg o a) = true) :
    ∀ (o : ℕ) (w : Word), isLegChain (Cat.readsAt ws lg o w) = true
  | _, [] => rfl
  | o, a :: rest => by
      simp only [PlusCatalogue.readsAt, isLegChain, hlg o a, isLegChain_readsAt lg hlg (o + 1) rest, Bool.and_self]

theorem legPiece_stdLegS (sel starts : ℕ → ℕ → ℕ → Bool) (i j o : ℕ) (a : Letter) :
    legPiece (Cat.stdLegS ws sel starts i j o a) = true := by
  unfold PlusCatalogue.stdLegS PlusCatalogue.stdLeg
  split_ifs <;> rfl

/-- **The local tensors of a local tensor with its legs followed by a composite starting with a tensor product**: the
local tensor, then those of the composite. -/
theorem wrapUnits_wrapOcc_comp (lg : ℕ → Letter → CExpr P.R.signature) (hlg : ∀ o a, legPiece (lg o a) = true)
    (k : Fin P.R.signature.coupons) (u v : Word) (a b g : CExpr P.R.signature) :
    wrapUnits (.comp (Cat.wrapOcc ws lg k u v) (.comp (.tensor a b) g)) =
      (k, chainFlags (Cat.readsAt ws lg 0 u), chainFlags (Cat.readsAt ws lg u.length v)) ::
        wrapUnits (.comp (.tensor a b) g) := by
  have h1 := isLegChain_readsAt Cat ws lg hlg 0 u
  have h2 := isLegChain_readsAt Cat ws lg hlg u.length v
  simp only [PlusCatalogue.wrapOcc, wrapUnits, h1, h2, Bool.and_self, ↓reduceIte, List.singleton_append]

/-- **The island sites of a detached tree**: the expansion `.comp incl rest` of a detached tree, its inclusion the
local tensor of the forced coupon `k` with its legs and its rest a composite starting with a tensor product, against
the island core `.comp (.table lCl pN root) core`, has the sites of the inclusion against the closure followed by the
island sites of the rest against `core`. -/
theorem islandSites_detached (fc : Fin P.R.signature.coupons → Bool) {d : ℕ} (c₁ : Fin d)
    (lg : ℕ → Letter → CExpr P.R.signature) (hlg : ∀ o a, legPiece (lg o a) = true)
    (k : Fin P.R.signature.coupons) (hk : fc k = true) (u v : Word) (a b g : CExpr P.R.signature)
    (lCl : ℕ) (pN root : ℕ × Bool) (core : CExpr P.R.signature) :
    islandSites fc c₁ (.comp (Cat.wrapOcc ws lg k u v) (.comp (.tensor a b) g)) (.comp (.table lCl pN root) core) =
      catSites ([], unitsForced fc c₁ (wrapUnits (Cat.wrapOcc ws lg k u v)))
        (islandSites fc c₁ (.comp (.tensor a b) g) core) := by
  have hw1 : wrapUnits (Cat.wrapOcc ws lg k u v) =
      [(k, chainFlags (Cat.readsAt ws lg 0 u), chainFlags (Cat.readsAt ws lg u.length v))] := by
    have h1 := isLegChain_readsAt Cat ws lg hlg 0 u
    have h2 := isLegChain_readsAt Cat ws lg hlg u.length v
    simp only [PlusCatalogue.wrapOcc, wrapUnits, h1, h2, Bool.and_self, ↓reduceIte]
  rw [hw1]
  exact islandSites_cons_forced fc c₁ (wrapUnits_wrapOcc_comp Cat ws lg hlg k u v a b g) hk
    (decoderUnits_comp_table lCl pN root core)

end Detached

end SymPlGH.Paper.Section14Record
