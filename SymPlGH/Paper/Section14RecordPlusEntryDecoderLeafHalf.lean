module

public import SymPlGH.Paper.Section14RecordPlusEntryDecoderLeafBend
public import SymPlGH.Paper.Section14RecordPlusEntryBridgeFixed
public import SymPlGH.Paper.Section14RecordPlusEntryIslandSites
public import SymPlGH.Paper.Section14RecordPlusEvalIsland

/-!
# The decoder leaf against the listed readout on halves (Lemma 14.37, Section 14.10)

A listed readout with no absorbed crossing is the readout coupon `K : A → Z` after the identity of the colour wire,
with a chain of legs on `Z` (`readoutLeafC`); the enlarged leaf of its island core is the decoder `D : [] → Z A`
read on `Z` beside the identity of `Aᵛ`, capped against `Aᵛ` between the identities of the rails, followed by the leaf
table (`decoderLeafC`, the leaf of `islandBody`). On the island sites the half of the enlarged leaf at the kept
positions is the half of the readout read through the identification inside the rail of `Z` (`halfU_decoderLeaf`):
the chain of legs matches the readers of the decoder at the kept marks (`matchAt_legChain`), the decoder and the
readout are related by the bend of their values (`hbend_of_value`), and the leaf is the rail step
(`halfU_leaf_rail_gen`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section14Record

open Matrix SymPlGH.Evaluation.Odd.Record
open SymPlGH.Record.Direct (CExpr CompressedExpansion OExpr WordProgram castSource portWordAt decoderExpr readsOn
  readsSlots Letter Word)
open scoped BigOperators Kronecker

/-! ## The two leaves -/

section Leaves

variable {n : ℕ} {S : CouponSignature n}

/-- **The listed readout with no absorbed crossing**: the readout coupon after the identity of the colour wire and the
identity of the empty word, with the chain of legs `lg` on its target word `Zw`, closed by the identity of the empty
word. -/
def readoutLeafC (pA pE : ℕ × Bool) (kr : Fin S.coupons) (lg : ℕ → Letter → CExpr S) (Zw : Word) : CExpr S :=
  .comp (.tensor (.identity pA) (.identity pE)) (.comp (.occ kr) (legChain lg (.identity pE) 1 Zw))

/-- **The enlarged leaf of a listed readout**: the decoder `kd` read on all its outputs but the last, beside the
identity of `Aᵛ`, capped against `Aᵛ` beside the identities of the word `pw` and of the empty word, between the
identities of `Aᵛ` and `A`, followed by the leaf table. -/
def decoderLeafC (kd : Fin S.coupons) (pV pw pe : ℕ × Bool) (pa l : ℕ) (p₁ p₀ : ℕ × Bool) : CExpr S :=
  .comp (.tensor (.identity pV) (.tensor (.comp (.tensor (decoderExpr kd pa) (.identity pV))
      (.tensor (.identity pw) (.tensor (.cap pV) (.identity pe)))) (.identity (pa, false))))
    (.table l p₁ p₀)

/-- The enlarged recursion of a listed readout is the enlarged leaf of its decoder. -/
theorem islandBody_dec (I : IslandPorts S) (l k : ℕ) (Zw : Word) {kd : Fin S.coupons} (hd : I.dec l = some kd) :
    islandBody I (.dec l Zw) k =
      some (decoderLeafC kd I.aV (I.wp k) I.empty I.a (I.labDl Zw) (I.wp (k + 1)) (I.wp k)) := by
  simp [islandBody, hd, decoderLeafC]

end Leaves

/-! ## The sites of the leaves -/

section Sites

variable {n : ℕ} {S : CouponSignature n} {d : ℕ}

/-- The sources of a list of flags: the `i`-th marked flag has the source `i`. -/
def flagSources : List Bool → List (Option ℕ)
  | [] => []
  | b :: fl => if b then some 0 :: shiftSrc 1 (flagSources fl) else none :: flagSources fl

theorem range_map_flags : ∀ (fl : List Bool) (c : ℕ),
    (List.range fl.length).map (fun o => if fl.getD o false then some (c + (fl.take o).count true) else none) =
      shiftSrc c (flagSources fl)
  | [], c => rfl
  | b :: fl, c => by
      rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map]
      have ih := range_map_flags fl (c + if b then 1 else 0)
      have e : ((fun o => if (b :: fl).getD o false then some (c + ((b :: fl).take o).count true) else none) ∘
          Nat.succ) = fun o => if fl.getD o false then some ((c + if b then 1 else 0) + (fl.take o).count true)
            else none := by
        funext o
        cases b <;> simp [List.take_succ_cons, List.count_cons, Nat.add_comm, Nat.add_left_comm]
      rw [e, ih]
      cases b
      · simp [flagSources, shiftSrc]
      · simp only [flagSources, if_true, shiftSrc, List.map_cons, List.map_map, Option.map_some, Nat.add_zero,
          if_true, List.cons.injEq, true_and]
        refine ⟨by simp, List.map_congr_left fun s _ => ?_⟩
        cases s <;> simp <;> omega

theorem chainSrc_eq_flagSources : ∀ c : CExpr S, chainSrc c = flagSources (chainFlags c)
  | .tensor l rest => by
      simp only [chainSrc, chainFlags, flagSources, chainSrc_eq_flagSources rest]
  | .occ _ => rfl
  | .read _ => rfl
  | .table _ _ _ => rfl
  | .identity _ => rfl
  | .cup _ => rfl
  | .cap _ => rfl
  | .select _ => rfl
  | .comp _ _ => rfl

theorem chainFlags_legChain (lg : ℕ → Letter → CExpr S) (p : ℕ × Bool) :
    ∀ (o : ℕ) (w : Word), (chainFlags (legChain lg (.identity p) o w)).length = w.length
  | _, [] => rfl
  | o, a :: rest => by simp [legChain, chainFlags, chainFlags_legChain lg p (o + 1) rest]

theorem isLegChain_legChain (lg : ℕ → Letter → CExpr S) (p : ℕ × Bool) :
    ∀ (o : ℕ) (w : Word), (∀ o' a, a ∈ w → legPiece (lg o' a) = true) →
      isLegChain (legChain lg (.identity p) o w) = true
  | _, [], _ => rfl
  | o, a :: rest, h => by
      simp only [legChain, isLegChain, h o a List.mem_cons_self, Bool.true_and]
      exact isLegChain_legChain lg p (o + 1) rest fun o' a' ha => h o' a' (List.mem_cons_of_mem _ ha)

theorem length_forcedChain (mk : ℕ → Letter → Bool) (lg : ℕ → Letter → CExpr S) (p : ℕ × Bool)
    (hmk : ∀ o a, mk o a = isReadLeg (lg o a)) :
    ∀ (o : ℕ) (w : Word), (forcedChain (d := d) mk o w).length =
      (chainFlags (legChain lg (.identity p) o w)).count true
  | _, [] => rfl
  | o, a :: rest => by
      have ih := length_forcedChain mk lg p hmk (o + 1) rest
      have hm := hmk o a
      unfold forcedChain
      simp only [legChain, chainFlags, List.count_cons]
      rw [← hm]
      cases mk o a <;> simp [ih]

theorem keptVals_shift_one (src : List (Option ℕ)) (t : Fin d) (y : List (Fin d)) :
    keptVals (shiftSrc 1 src) (t :: y) = keptVals src y :=
  keptVals_append_right (src := src) (y₁ := [t]) (y₂ := y)

/-- **The island sites of the two leaves**: the decoder takes its variable from the readout and its reads from the
marked legs of the chain; the readout carries no forced label. -/
theorem islandSites_leaf (fc : Fin S.coupons → Bool) (c₁ : Fin d) (pA pE : ℕ × Bool) (kr kd : Fin S.coupons)
    (lg : ℕ → Letter → CExpr S) (Zw : Word) (pV pw pe : ℕ × Bool) (pa l : ℕ) (p₁ p₀ : ℕ × Bool)
    (hpiece : ∀ o a, a ∈ Zw → legPiece (lg o a) = true) (hfr : fc kr = false)
    (hZs : ((S.output kd).dropLast).length = Zw.length) :
    islandSites fc c₁ (readoutLeafC pA pE kr lg Zw) (decoderLeafC kd pV pw pe pa l p₁ p₀) =
      (some 0 :: shiftSrc 1 (chainSrc (legChain lg (.identity pE) 1 Zw)),
        none :: List.replicate ((chainFlags (legChain lg (.identity pE) 1 Zw)).count true) none) := by
  have hw : wrapUnits (readoutLeafC pA pE kr lg Zw) =
      [(kr, [false], chainFlags (legChain lg (.identity pE) 1 Zw))] := by
    simp [readoutLeafC, wrapUnits, isLegChain, legPiece, isLegChain_legChain lg pE 1 Zw hpiece, chainFlags,
      isReadLeg]
  have hd : decoderUnits (decoderLeafC (S := S) kd pV pw pe pa l p₁ p₀) = [(kd, ((S.output kd).dropLast).length)] := by
    simp [decoderLeafC, decoderUnits, decoderExpr]
  have hfl := chainFlags_legChain lg pE 1 Zw
  unfold islandSites
  rw [hw, hd]
  simp only [readoutUnits, hfr, Bool.false_eq_true, if_false, List.nil_append, List.append_nil, List.zipIdx_cons,
    List.zipIdx_nil, List.flatMap_cons, List.flatMap_nil, List.getElem?_cons_zero, decoderSrc, unitsForced,
    List.count_cons, List.count_nil]
  refine Prod.ext ?_ ?_
  · simp only [List.append_nil, List.cons.injEq, true_and]
    refine ⟨rfl, ?_⟩
    rw [hZs, ← hfl, chainSrc_eq_flagSources, ← range_map_flags]
    refine List.map_congr_left fun o _ => ?_
    simp [outPos, Nat.add_comm]
  · simp

end Sites

/-! ## The value of the cap retyped -/

section CapValue

variable {n : ℕ} {S : CouponSignature n} {𝕜 : Type} [CommRing 𝕜] {dim : Fin n → ℕ}
  {mat : ∀ k, Matrix (WordIdx dim (S.output k)) (WordIdx dim (S.input k)) 𝕜}

theorem value_tensor_id_id (u v : List (Fin n)) :
    Expr.value dim mat (Expr.tensor (Expr.id (S := S) u) (Expr.id v)) = 1 := by
  simp only [Expr.value, one_kronecker_one]
  exact Matrix.submatrix_one_equiv _

/-- **The cap of `A Aᵛ` between the identities of `Z` and of the empty word**, retyped to `(Z A) Aᵛ → Z`, has the
value of the cap on the last two letters. -/
theorem value_capRetyped {Z : List (Fin n)} {aV a : Fin n} (Ecap : Expr S [a, aV] [])
    (capv : WordIdx dim [a] → WordIdx dim [aV] → 𝕜)
    (hcapv : ∀ x, Expr.value dim mat Ecap () x = capv (appendEquiv dim [a] [aV] x).1 (appendEquiv dim [a] [aV] x).2)
    (h3 : Z ++ ([a, aV] ++ []) = (Z ++ [a]) ++ [aV]) (hZ : Z ++ ([] ++ []) = Z)
    (o : WordIdx dim Z) (x : WordIdx dim ((Z ++ [a]) ++ [aV])) :
    Expr.value dim mat (castTarget hZ (castSource h3 (Expr.tensor (Expr.id Z) (Expr.tensor Ecap (Expr.id []))))) o x =
      (if (appendEquiv dim Z [a] (appendEquiv dim (Z ++ [a]) [aV] x).1).1 = o then 1 else 0) *
        capv (appendEquiv dim Z [a] (appendEquiv dim (Z ++ [a]) [aV] x).1).2 (appendEquiv dim (Z ++ [a]) [aV] x).2 := by
  rw [value_castST]
  have ex : cast (congrArg (WordIdx dim) h3.symm) x = assocIdx dim Z [a] [aV] x :=
    cast_assoc_eq dim Z [a] [aV] h3.symm x
  have eo : (appendEquiv dim Z [] (cast (congrArg (WordIdx dim) hZ.symm) o)).1 = o := by
    rw [appendEquiv_nil_right, ← cast_nil_eq dim Z (List.append_nil Z), cast_cast, cast_eq]
  simp only [Expr.value, Matrix.submatrix_apply, kroneckerMap_apply, Matrix.one_apply]
  have ea := appendEquiv_assocIdx dim Z [a] [aV] x
  rw [ex]
  erw [ea, eo]
  have en : ∀ z : WordIdx dim ([a, aV] ++ []), appendEquiv dim [a, aV] [] z = (z, ()) := fun z => by
    obtain ⟨i, j, ⟨⟩⟩ := z
    rfl
  have e0 : ∀ u : WordIdx dim (([] : List (Fin n)) ++ []), appendEquiv dim ([] : List (Fin n)) [] u = ((), ()) :=
    fun _ => rfl
  erw [en, e0]
  simp only [if_true, mul_one]
  have hc := hcapv ((appendEquiv dim [a] [aV]).symm ((appendEquiv dim Z [a] (appendEquiv dim (Z ++ [a]) [aV] x).1).2,
      (appendEquiv dim (Z ++ [a]) [aV] x).2))
  rw [Equiv.apply_symm_apply] at hc
  rw [hc]
  by_cases h : o = (appendEquiv dim Z [a] (appendEquiv dim (Z ++ [a]) [aV] x).1).1
  · simp [h]
  · simp [h, Ne.symm h]

end CapValue

/-! ## Expansions and marks -/

section Expansions

variable {n : ℕ} {S : CouponSignature n} {d : ℕ}

theorem expandVars_identity_at {X : CompressedExpansion S} {ws : WordProgram} (p : ℕ × Bool) {w : List (Fin n)}
    (hw : (portWordAt ws p).map X.letterOf = w) :
    CExpr.expandVars X ws (.identity p) = some (⟨w, w, Expr.id w⟩, []) := by
  subst hw
  rfl

theorem expandVars_comp_cast {X : CompressedExpansion S} {ws : WordProgram} {f g : CExpr S}
    {u v v' w : List (Fin n)} {e : OExpr S u v} {e' : OExpr S v' w} {pf pg : List ℕ}
    (hf : CExpr.expandVars X ws f = some (⟨u, v, e⟩, pf)) (hg : CExpr.expandVars X ws g = some (⟨v', w, e'⟩, pg))
    (h : v' = v) :
    CExpr.expandVars X ws (.comp f g) =
      some (⟨u, w, Expr.comp e (castSource h e')⟩, pf.map (· + 1) ++ pg.map (· + (1 + Expr.arity e))) := by
  simp only [CExpr.expandVars, hf, hg, dif_pos h]

/-- **A chain of legs expands** to a map on its word when every leg has the expansion of a reader, a selection or an
identity of its letter. -/
theorem expandVars_legChain_exists {X : CompressedExpansion S} {ws : WordProgram} (lg : ℕ → Letter → CExpr S)
    (p : ℕ × Bool) (hp : (portWordAt ws p).map X.letterOf = []) :
    ∀ (o : ℕ) (w : Word), (∀ o' a, a ∈ w → LegExp X ws (lg o' a) (X.letterOf a) (isReadLeg (lg o' a))) →
      ∃ (E : OExpr S (w.map X.letterOf) (w.map X.letterOf)) (ps : List ℕ),
        CExpr.expandVars X ws (legChain lg (.identity p) o w) = some (⟨_, _, E⟩, ps)
  | _, [], _ => ⟨_, _, expandVars_identity_at p hp⟩
  | o, a :: rest, hl => by
      obtain ⟨E, ps, hE⟩ := expandVars_legChain_exists lg p hp (o + 1) rest
        (fun o' a' ha => hl o' a' (List.mem_cons_of_mem _ ha))
      rcases hl o a List.mem_cons_self with ⟨_, h1 | h1⟩ | ⟨_, h1⟩
      · exact ⟨_, _, expandVars_tensor_eq h1 hE⟩
      · exact ⟨_, _, expandVars_tensor_eq h1 hE⟩
      · exact ⟨_, _, expandVars_tensor_eq h1 hE⟩

theorem keptPos_compM_nil (src : List (Option ℕ)) (p : List ℕ) {u v : List (Fin n)} (f : Expr S u v) :
    keptPos src (compM p [] f) = compM (keptPos src p) [] f := by
  simp [compM, keptPos_map]

theorem keptPos_whiskerMarks (src : List (Option ℕ)) (p : List ℕ) (X : List (Fin n)) {u v : List (Fin n)}
    (F : Expr S u v) : keptPos src (whiskerMarks p X F) = whiskerMarks (keptPos src p) X F := by
  simp [whiskerMarks, keptPos_map, List.map_map]

theorem keptPos_nilCompMarks (src : List (Option ℕ)) (p : List ℕ) {u v : List (Fin n)} (f : Expr S u v) :
    keptPos src (nilCompMarks p f) = nilCompMarks (keptPos src p) f := by
  simp [nilCompMarks, keptPos_map]

theorem keptPos_compM_zero (src : List (Option ℕ)) (q : List ℕ) {u v : List (Fin n)} (f : Expr S u v) :
    keptPos (some 0 :: shiftSrc 1 src) (compM [0] q f) = compM [0] (keptPos src q) f := by
  simp only [compM, List.map_cons, List.map_nil, List.cons_append, List.nil_append, keptPos_cons_some, keptPos_shift,
    keptPos_map]

theorem compM_congr_arity (p q : List ℕ) {u v u' v' : List (Fin n)} (f : Expr S u v) (f' : Expr S u' v')
    (h : Expr.arity f = Expr.arity f') : compM p q f = compM p q f' := by
  simp [compM, h]

theorem wrapUnits_readoutLeafC (pA pE : ℕ × Bool) (kr : Fin S.coupons) (lg : ℕ → Letter → CExpr S) (Zw : Word)
    (hpiece : ∀ o a, a ∈ Zw → legPiece (lg o a) = true) :
    wrapUnits (readoutLeafC pA pE kr lg Zw) = [(kr, [false], chainFlags (legChain lg (.identity pE) 1 Zw))] := by
  simp [readoutLeafC, wrapUnits, isLegChain, legPiece, isLegChain_legChain lg pE 1 Zw hpiece, chainFlags, isReadLeg]

theorem decoderUnits_decoderLeafC (kd : Fin S.coupons) (pV pw pe : ℕ × Bool) (pa l : ℕ) (p₁ p₀ : ℕ × Bool) :
    decoderUnits (decoderLeafC (S := S) kd pV pw pe pa l p₁ p₀) = [(kd, ((S.output kd).dropLast).length)] := by
  simp [decoderLeafC, decoderUnits, decoderExpr]

theorem length_flagSources : ∀ fl : List Bool, (flagSources fl).length = fl.length
  | [] => rfl
  | b :: fl => by cases b <;> simp [flagSources, shiftSrc, length_flagSources fl]

end Expansions

/-! ## The decoder leaf on halves -/

section Half

variable {n : ℕ} {S : CouponSignature n} {𝕜 : Type} [CommRing 𝕜] {Λ : Type} [Fintype Λ] [DecidableEq Λ]
  {H : Type} [Group H] {G : Type} [Fintype G] {d : ℕ}
variable {A : RegAlgebra Λ 𝕜} {dim : Fin n → ℕ} {σ : Fin n → H}
  {P : H → ∀ a, RefPassage Λ (Fin (dim a)) 𝕜}
  {mat : ∀ k, Matrix (WordIdx dim (S.output k)) (WordIdx dim (S.input k)) 𝕜}
  {Pi : H → G → Matrix (Λ × Λ) (Λ × Λ) 𝕜} {readers : Fin n → ℕ}
  {Θ : H → ∀ a, Fin (readers a) → Matrix (Λ × WordIdx dim [a]) (Λ × WordIdx dim [a]) 𝕜}
  {code : G ↪ Fin d} {hr : ∀ a, readers a ≤ d}
  {X Xe : CompressedExpansion S} {ws ws' : WordProgram} {fc : Fin S.coupons → Bool} {c₁ : Fin d} {aV a : Fin n}
  {R : ∀ v : List (Fin n), WordIdx dim v → WordIdx dim ([aV] ++ (v ++ [a])) → 𝕜} {cp : Expr S [aV] [a]}

theorem plainAt_id (w : List (Fin n)) : PlainAt dim σ P mat (Expr.id (S := S) w) := fun ρ => by
  simpa [Expr.value] using plain_one (wordPassageAt σ P w (leftLift σ w ρ))

set_option maxHeartbeats 4000000 in
/-- **The decoder leaf against the listed readout on halves**: the readout and its enlarged leaf expand from the
colour wire and from the enlarged leg to the word `Z` of the readout; their island sites have the lengths of their
variables and no forced label; and at every tuple the half of the enlarged leaf at the kept positions is the half of
the readout read through the identification inside the rail of `Z`. -/
theorem halfU_decoderLeaf (complete : ∀ t, ∑ g, Pi t g = 1) (readers_complete : ∀ l a, ∑ i, Θ l a i = 1)
    (hσv : σ aV = 1) (hσa : σ a = 1) (lg : ℕ → Letter → CExpr S) (Zw : Word) (kr kd : Fin S.coupons)
    (pA pE pV pw pe p₁ p₀ : ℕ × Bool) (pa l : ℕ)
    (hpA : (portWordAt ws pA).map X.letterOf = [a]) (hpE : (portWordAt ws pE).map X.letterOf = [])
    (hpiece : ∀ o a', a' ∈ Zw → legPiece (lg o a') = true)
    (hlg : ∀ o a', a' ∈ Zw → LegExp X ws (lg o a') (X.letterOf a') (isReadLeg (lg o a')))
    (hkri : S.input kr = [a]) (hkro : S.output kr = Zw.map X.letterOf) (hfr : fc kr = false)
    (hpV : (portWordAt ws' pV).map Xe.letterOf = [aV]) (hpa : (portWordAt ws' (pa, false)).map Xe.letterOf = [a])
    (hpw : (portWordAt ws' pw).map Xe.letterOf = Zw.map X.letterOf)
    (hpe : (portWordAt ws' pe).map Xe.letterOf = [])
    (hkdi : S.input kd = []) (hkdo : S.output kd = Zw.map X.letterOf ++ [a])
    (Ecap : OExpr S [a, aV] []) (hcapX : CExpr.expandVars Xe ws' (.cap pV) = some (⟨[a, aV], [], Ecap⟩, []))
    (hcapP : PlainAt dim σ P mat Ecap) (capv : WordIdx dim [a] → WordIdx dim [aV] → 𝕜)
    (hcapv : ∀ x, Expr.value dim mat Ecap () x = capv (appendEquiv dim [a] [aV] x).1 (appendEquiv dim [a] [aV] x).2)
    (Edl : OExpr S ([aV] ++ (Zw.map X.letterOf ++ [a])) (Zw.map X.letterOf))
    (hdlX : CExpr.expandVars Xe ws' (.table l p₁ p₀) = some (⟨_, _, Edl⟩, []))
    (hdlP : PlainAt dim σ P mat Edl) (hdlv : ∀ o x, Expr.value dim mat Edl o x = R (Zw.map X.letterOf) o x)
    (hcp : PlainAt dim σ P mat cp)
    (hval : ∀ o v, ∑ x, capv x v * Expr.value dim mat (castSource hkdi (castTarget hkdo (Expr.coupon kd)))
        ((appendEquiv dim (Zw.map X.letterOf) [a]).symm (o, x)) () =
      ∑ y, Expr.value dim mat (castSource hkri (castTarget hkro (Expr.coupon kr))) o y * Expr.value dim mat cp y v) :
    ∃ (EF : OExpr S [a] (Zw.map X.letterOf)) (psF : List ℕ) (Ee : OExpr S [aV, aV, a] (Zw.map X.letterOf))
      (psE : List ℕ),
      CExpr.expandVars X ws (readoutLeafC pA pE kr lg Zw) = some (⟨[a], _, EF⟩, psF) ∧
      CExpr.expandVars Xe ws' (decoderLeafC kd pV pw pe pa l p₁ p₀) = some (⟨[aV, aV, a], _, Ee⟩, psE) ∧
      (∀ o ∈ (islandSites fc c₁ (readoutLeafC pA pE kr lg Zw) (decoderLeafC kd pV pw pe pa l p₁ p₀)).2, o = none) ∧
      (islandSites fc c₁ (readoutLeafC pA pE kr lg Zw) (decoderLeafC kd pV pw pe pa l p₁ p₀)).1.length =
        psE.length ∧
      (islandSites fc c₁ (readoutLeafC pA pE kr lg Zw) (decoderLeafC kd pV pw pe pa l p₁ p₀)).2.length =
        psF.length ∧
      (∀ s ∈ (islandSites fc c₁ (readoutLeafC pA pE kr lg Zw) (decoderLeafC kd pV pw pe pa l p₁ p₀)).1,
        ∀ i ∈ s, i < psF.length) ∧
      (readoutUnits fc 0 (wrapUnits (readoutLeafC pA pE kr lg Zw))).length =
        (decoderUnits (decoderLeafC (S := S) kd pV pw pe pa l p₁ p₀)).length ∧
      ∀ y : List (Fin d), y.length = psF.length → ∀ ρ,
        halfU A dim σ P mat Pi readers Θ code hr ρ Ee
            (keptPos (islandSites fc c₁ (readoutLeafC pA pE kr lg Zw)
              (decoderLeafC kd pV pw pe pa l p₁ p₀)).1 psE)
            (keptVals (islandSites fc c₁ (readoutLeafC pA pE kr lg Zw)
              (decoderLeafC kd pV pw pe pa l p₁ p₀)).1 y) =
          railHalf σ P aV a (R (Zw.map X.letterOf)) (Expr.value dim mat cp) ρ
            (halfU A dim σ P mat Pi readers Θ code hr (leftLift σ [a] ρ) EF psF y) := by
  -- the words
  have hZs : (S.output kd).dropLast = (Zw.map X.letterOf) := by rw [hkdo]; simp
  -- the chain of legs and its match against one reader layer
  obtain ⟨E₂, ps₂, hE₂⟩ := expandVars_legChain_exists lg pE hpE 1 Zw hlg
  have hc₀ : CExpr.expandVars X ws (.identity pE) = some (⟨[], [], Expr.id []⟩, []) := expandVars_identity_at pE hpE
  obtain ⟨E₂', ps₂', hsel, hls₂, hlf₂, hb₂, H₂⟩ :=
    matchAt_legChain A dim σ P mat Pi readers Θ code hr X Xe ws ws' complete readers_complete lg
      (fun o a' => isReadLeg (lg o a')) (.identity pE) hc₀ 1 Zw hlg E₂ ps₂ hE₂
  rw [expandVars_select] at hsel
  simp only [Option.some.injEq, Prod.mk.injEq] at hsel
  obtain ⟨hs, rfl⟩ := hsel
  cases hs
  set S2 := srcChain (fun o a' => isReadLeg (lg o a')) 1 Zw with hS2
  have hcs : chainSrc (legChain lg (.identity pE) 1 Zw) = S2 :=
    chainSrc_legChain lg (.identity pE) (fun _ _ h => by cases h) 1 Zw
  have hcount : ps₂.length = (chainFlags (legChain lg (.identity pE) 1 Zw)).count true := by
    rw [← hlf₂, length_forcedChain _ lg pE (fun _ _ => rfl)]
  -- the sites
  have hsites := islandSites_leaf (d := d) fc c₁ pA pE kr kd lg Zw pV pw pe pa l p₁ p₀ hpiece hfr
    (by rw [hZs]; simp)
  rw [hcs] at hsites
  -- the public expansion
  have hL₁ : CExpr.expandVars X ws (.tensor (.identity pA) (.identity pE)) =
      some (⟨[a] ++ [], [a] ++ [], Expr.tensor (Expr.id [a]) (Expr.id [])⟩, []) := by
    rw [expandVars_tensor_eq (expandVars_identity_at pA hpA) hc₀]
    rfl
  have hocc : ∀ k : Fin S.coupons, CExpr.expandVars X ws (.occ k) =
      some (⟨S.input k, S.output k, Expr.coupon k⟩, [0]) := fun _ => rfl
  have hK := expandVars_comp_cast (hocc kr) hE₂ hkro.symm
  have hF := expandVars_comp_cast hL₁ hK (hkri : S.input kr = [a] ++ [])
  set Kc : Expr S [a] (Zw.map X.letterOf) := castSource hkri (castTarget hkro (Expr.coupon kr)) with hKc
  have hFe : Expr.comp (Expr.tensor (Expr.id (S := S) [a]) (Expr.id []))
      (castSource (hkri : S.input kr = [a] ++ []) (Expr.comp (Expr.coupon kr) (castSource hkro.symm E₂))) =
      Expr.comp (Expr.tensor (Expr.id (S := S) [a]) (Expr.id [])) (Expr.comp Kc E₂) := by
    rw [comp_castSource_eq hkro.symm (Expr.coupon kr) E₂, castSource_comp_eq]
  rw [hFe] at hF
  -- the private expansion
  have hpaid := expandVars_identity_at (X := Xe) (ws := ws') (pa, false) hpa
  have hpVid := expandVars_identity_at (X := Xe) (ws := ws') pV hpV
  have hT : CExpr.expandVars Xe ws' (.tensor (.select (Zw.map X.letterOf)) (.identity (pa, false))) =
      some (⟨(Zw.map X.letterOf) ++ [a], (Zw.map X.letterOf) ++ [a], Expr.tensor (readsOn (Zw.map X.letterOf)) (Expr.id [a])⟩,
        (readsSlots (Zw.map X.letterOf)).map (· + 1) ++ ([] : List ℕ).map (· + (1 + Expr.arity (readsOn (S := S) (Zw.map X.letterOf))))) :=
    expandVars_tensor_eq (expandVars_select Xe ws' (Zw.map X.letterOf)) hpaid
  have hocc' : CExpr.expandVars Xe ws' (.occ kd) = some (⟨S.input kd, S.output kd, Expr.coupon kd⟩, [0]) := rfl
  have hC := expandVars_comp_cast hocc' hT hkdo.symm
  have hsel0 : CExpr.expandVars Xe ws' (.select ([] : List (Fin n))) = some (⟨[], [], Expr.id []⟩, []) := rfl
  have hDEC := expandVars_comp_cast hsel0 hC hkdi
  have hdec : decoderExpr kd pa = CExpr.comp (.select []) (.comp (.occ kd) (.tensor (.select (Zw.map X.letterOf)) (.identity (pa, false)))) := by
    simp only [decoderExpr, hkdi, hZs]
  rw [← hdec] at hDEC
  have hX₁ := expandVars_tensor_eq hDEC hpVid
  have hCAPS := expandVars_tensor_eq (expandVars_identity_at (X := Xe) (ws := ws') pw hpw)
    (expandVars_tensor_eq hcapX (expandVars_identity_at (X := Xe) (ws := ws') pe hpe))
  have h3 : (Zw.map X.letterOf) ++ ([a, aV] ++ []) = ((Zw.map X.letterOf) ++ [a]) ++ [aV] := by simp
  have hMID := expandVars_comp_cast hX₁ hCAPS h3
  have hW := expandVars_tensor_eq hpVid (expandVars_tensor_eq hMID hpaid)
  have h4 : [aV] ++ ((Zw.map X.letterOf) ++ [a]) = [aV] ++ (((Zw.map X.letterOf) ++ ([] ++ [])) ++ [a]) := by simp
  have hE := expandVars_comp_cast hW hdlX h4
  have hZ : (Zw.map X.letterOf) ++ ([] ++ []) = (Zw.map X.letterOf) := by simp
  set Dc : Expr S [] ((Zw.map X.letterOf) ++ [a]) := castSource hkdi (castTarget hkdo (Expr.coupon kd)) with hDc
  set CAPS := Expr.tensor (Expr.id (S := S) (Zw.map X.letterOf)) (Expr.tensor Ecap (Expr.id [])) with hCAPSdef
  set capS : Expr S (((Zw.map X.letterOf) ++ [a]) ++ [aV]) (Zw.map X.letterOf) := castTarget hZ (castSource h3 CAPS) with hcapS
  set T := Expr.tensor (readsOn (S := S) (Zw.map X.letterOf)) (Expr.id [a]) with hTdef
  set DT : Expr S [] ((Zw.map X.letterOf) ++ [a]) := Expr.comp (Expr.id []) (Expr.comp Dc T) with hDT
  have hEe : Expr.comp (Expr.tensor (Expr.id [aV]) (Expr.tensor (Expr.comp (Expr.tensor
      (Expr.comp (Expr.id []) (castSource hkdi (Expr.comp (Expr.coupon kd) (castSource hkdo.symm T))))
      (Expr.id [aV])) (castSource h3 CAPS)) (Expr.id [a]))) (castSource h4 Edl) =
      Expr.comp (Expr.tensor (Expr.id [aV]) (Expr.tensor (Expr.comp (Expr.tensor DT (Expr.id [aV])) capS)
        (Expr.id [a]))) Edl := by
    rw [comp_castSource_eq h4, castTarget_tensor_mid hZ, castTarget_comp_eq, comp_castSource_eq hkdo.symm,
      castSource_comp_eq]
  rw [hEe] at hE
  have hE' : CExpr.expandVars Xe ws' (decoderLeafC kd pV pw pe pa l p₁ p₀) =
      some (⟨[aV, aV, a], _, Expr.comp (Expr.tensor (Expr.id [aV]) (Expr.tensor (Expr.comp (Expr.tensor DT
        (Expr.id [aV])) capS) (Expr.id [a]))) Edl⟩,
        compM (whiskerMarks (compM (compM (nilCompMarks (compM [0] (compM (readsSlots (Zw.map X.letterOf)) [] (readsOn (S := S) (Zw.map X.letterOf)))
          (Expr.coupon kd)) (Expr.id [])) [] DT) [] (Expr.tensor DT (Expr.id [aV]))) [aV]
          (Expr.comp (Expr.tensor DT (Expr.id [aV])) capS)) []
          (Expr.tensor (Expr.id [aV]) (Expr.tensor (Expr.comp (Expr.tensor DT (Expr.id [aV])) capS) (Expr.id [a])))) :=
    hE
  have hF' : CExpr.expandVars X ws (readoutLeafC pA pE kr lg Zw) =
      some (⟨[a], _, Expr.comp (Expr.tensor (Expr.id (S := S) [a]) (Expr.id [])) (Expr.comp Kc E₂)⟩,
        nilCompMarks (compM [0] ps₂ (Expr.coupon kr)) (Expr.tensor (Expr.id (S := S) [a]) (Expr.id []))) := hF
  refine ⟨_, _, _, _, hF', hE', ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hsites]
    intro o ho
    simp only [List.mem_cons, List.mem_replicate] at ho
    rcases ho with rfl | ⟨_, rfl⟩ <;> rfl
  · rw [hsites]
    simp [compM, whiskerMarks, nilCompMarks, shiftSrc, hcs.symm, chainSrc_eq_flagSources, length_flagSources,
      chainFlags_legChain, SymPlGH.Record.Direct.length_readsSlots]
  · rw [hsites]
    simp [hcount, nilCompMarks, compM]
  · rw [hsites]
    intro s hs i hi
    simp only [nilCompMarks, compM, List.length_append, List.length_map, List.length_cons, List.length_nil]
    rcases List.mem_cons.mp hs with rfl | hs
    · cases hi
      omega
    · obtain ⟨s₀, hs₀, rfl⟩ := List.mem_map.mp hs
      obtain ⟨j, hj, rfl⟩ := Option.mem_map.mp hi
      have := hb₂ s₀ hs₀ j hj
      omega
  · simp [wrapUnits_readoutLeafC pA pE kr lg Zw hpiece, readoutUnits, hfr, decoderUnits_decoderLeafC]
  intro y hy ρ
  obtain ⟨t, y₂, rfl⟩ : ∃ t y₂, y = t :: y₂ := by
    cases y with
    | nil => simp [nilCompMarks, compM] at hy
    | cons t y₂ => exact ⟨t, y₂, rfl⟩
  have hy₂ : y₂.length = ps₂.length := by simp [nilCompMarks, compM] at hy; omega
  set pR := keptPos S2 (readsSlots (Zw.map X.letterOf)) with hpR
  set yR := keptVals S2 y₂ with hyR
  have bR : ∀ p ∈ pR, p < Expr.arity (readsOn (S := S) (Zw.map X.letterOf)) := fun p hp =>
    (SymPlGH.Record.Direct.readsSlots_spec (S := S) (Zw.map X.letterOf)).2 p (keptPos_sub _ _ p hp)
  have lR : yR.length = pR.length := length_keptVals hls₂ (fun s hs i hi => hy₂ ▸ hb₂ s hs i hi)
  have hle := (H₂ y₂ hy₂).2 (forcedOK_of_none (mem_forcedChain _ 1 Zw) y₂)
  have bK : ∀ p ∈ ([0] : List ℕ), p < Expr.arity Kc := by
    intro p hp; simp only [List.mem_singleton] at hp; subst hp; exact arity_pos_gen Kc
  have bDc : ∀ p ∈ ([0] : List ℕ), p < Expr.arity Dc := by
    intro p hp; simp only [List.mem_singleton] at hp; subst hp; exact arity_pos_gen Dc
  -- the public half
  have hpub : ∀ l, halfU A dim σ P mat Pi readers Θ code hr l
      (Expr.comp (Expr.tensor (Expr.id (S := S) [a]) (Expr.id [])) (Expr.comp Kc E₂))
      (nilCompMarks (compM [0] ps₂ (Expr.coupon kr)) (Expr.tensor (Expr.id (S := S) [a]) (Expr.id []))) (t :: y₂) =
      halfU A dim σ P mat Pi readers Θ code hr l (Expr.comp Kc (readsOn (Zw.map X.letterOf))) (compM [0] pR Kc) (t :: yR) := by
    intro l
    rw [nilCompMarks, halfU_comp_nil_left complete readers_complete, value_tensor_id_id, one_kronecker_one,
      Matrix.mul_one, compM_congr_arity [0] ps₂ (Expr.coupon kr) Kc (by simp [hKc])]
    have h := LiftEq.comp (A := A) (σ := σ) (P := P) (mat := mat) (Pi := Pi) (Θ := Θ) (code := code) (hr := hr)
      complete (f := Kc) (f' := Kc) (pf := [0]) (pf' := [0]) (yf := [t]) (yf' := [t]) bK bK rfl rfl
      (LiftEq.refl _ _ _) hle
    simp only [halfU, liftU]
    rw [show compM [0] ps₂ Kc = [0].map (· + 1) ++ ps₂.map (· + (1 + Expr.arity Kc)) from rfl,
      show compM [0] pR Kc = [0].map (· + 1) ++ pR.map (· + (1 + Expr.arity Kc)) from rfl]
    exact congrArg (fun M => atUnit A M * _) (h l)
  -- the private half
  have hcap : PlainAt dim σ P mat capS :=
    plainAt_castST h3 hZ (plainAt_tensor (plainAt_id _) (plainAt_tensor hcapP (plainAt_id []) rfl)
      (by simp [hσv, hσa]))
  have hcapv' := value_capRetyped (mat := mat) Ecap capv hcapv h3 hZ
  have hbend := hbend_of_value (A := A) (Pi := Pi) (Θ := Θ) (code := code) (hr := hr) complete readers_complete
    aV a hσv hσa Dc Kc (markedCoupon_cast hkdi hkdo (markedCoupon_coupon complete readers_complete kd))
    (markedCoupon_cast hkri hkro (markedCoupon_coupon complete readers_complete kr)) capS hcap cp hcp capv hcapv'
    hval
  have bDT : ∀ p ∈ nilCompMarks (compM [0] (compM pR [] (readsOn (S := S) (Zw.map X.letterOf))) Dc)
      (Expr.id (S := S) []),
      p < Expr.arity DT := by
    intro p hp
    simp only [nilCompMarks, compM, List.map_nil, List.nil_append, List.append_nil, List.map_cons, List.map_map,
      List.mem_map, List.mem_cons, List.cons_append, Function.comp_def] at hp
    simp only [hDT, hTdef, Expr.arity]
    rcases hp with h | ⟨r, hr', h⟩
    · simp only [Expr.arity] at h; omega
    · have := bR r hr'; simp only [Expr.arity] at h; omega
  have lDT : (t :: yR).length = (nilCompMarks (compM [0] (compM pR [] (readsOn (S := S) (Zw.map X.letterOf))) Dc)
      (Expr.id (S := S) [])).length := by
    simp [nilCompMarks, compM, lR]
  have eDT : ∀ l, liftU A dim σ P mat Pi readers Θ code hr l DT
      (nilCompMarks (compM [0] (compM pR [] (readsOn (S := S) (Zw.map X.letterOf))) Dc) (Expr.id (S := S) []))
        (t :: yR) =
      liftU A dim σ P mat Pi readers Θ code hr l (Expr.tensor (readsOn (Zw.map X.letterOf)) (Expr.id [a]))
          (compM pR [] (readsOn (S := S) (Zw.map X.letterOf))) yR *
        liftU A dim σ P mat Pi readers Θ code hr l Dc [0] [t] := by
    intro l
    simp only [liftU]
    rw [nilCompMarks]
    have e1 := atUnit_liftSum_comp A dim σ P mat Pi readers Θ code hr complete l (Expr.id (S := S) [])
      (Expr.comp Dc T) (pf := []) (pg := compM [0] (compM pR [] (readsOn (S := S) (Zw.map X.letterOf))) Dc) (t :: yR) (by simp)
    simp only [List.length_nil, List.take_zero, List.drop_zero] at e1
    have hid := liftU_id (A := A) (σ := σ) (P := P) (mat := mat) (Pi := Pi) (Θ := Θ) (code := code) (hr := hr)
      complete readers_complete l ([] : List (Fin n))
    simp only [liftU] at hid
    rw [e1, hid, Matrix.mul_one]
    exact atUnit_liftSum_comp A dim σ P mat Pi readers Θ code hr complete l Dc T (pf := [0])
      (pg := compM pR [] (readsOn (S := S) (Zw.map X.letterOf))) (t :: yR) bDc
  rw [hsites, keptVals_some_zero_shift, keptPos_compM_nil, keptPos_whiskerMarks, keptPos_compM_nil,
    keptPos_compM_nil, keptPos_nilCompMarks, keptPos_compM_zero, keptPos_compM_nil,
    compM_congr_arity [0] (compM pR [] (readsOn (S := S) (Zw.map X.letterOf))) (Expr.coupon kd) Dc (by simp [hDc]), hpub]
  exact halfU_leaf_rail_gen complete readers_complete aV a hσv hσa Dc Kc (readsOn (Zw.map X.letterOf)) bR DT bDT capS hcap cp hcp
    capv hcapv' hbend Edl hdlP (R (Zw.map X.letterOf)) hdlv t yR lR lDT eDT ρ

end Half

end SymPlGH.Paper.Section14Record
