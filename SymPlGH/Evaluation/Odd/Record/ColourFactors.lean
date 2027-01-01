module

public import SymPlGH.Evaluation.Odd.Record.ColourStates
public import SymPlGH.Evaluation.Odd.Record.SpanningProof
public import SymPlGH.Evaluation.Odd.Phase.CheckEntries

/-!
# Coloured states as tensors on colours

See Section 15.

A state `f` of a word `W` with a colouring `c` of its positions over its letters is the coloured factor
`cF W c f`: the lift of its tensor along the colours (`liftVec`). Reindexings of states lift to
reindexings of coloured factors along the same bijection when the colours correspond (`reidx_lift`);
tensor products of coloured states are coloured states of the concatenated word with the concatenated
colours (`cFL_tensor`). Hence the exponent product of the coloured factors of a list of coloured
generators is the coloured factor of the exponent product of the states, coloured by `expColours`
(`expF_reidxC`), and a placed exponent product on a colour sequence `cls` is the lift of the tensor of a
routing of the exponent product along a colour-preserving bijection (`placedSet_subsetC`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix Equiv
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Algebra.SuperPoly
open scoped BigOperators

namespace VerificationData

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {V : VerificationData R laws}
variable {C : Type} [Fintype C] [LinearOrder C]

/-- **The coloured factor of a state** with a colouring of its positions. -/
def cF {W : List (Fin V.pieces)} (c : Fin W.length → C) (f : V.NMor [] W) : Factor C (C × V.SiteVar) :=
  ⟨W.length, c, liftVec c (stVec f)⟩

end VerificationData

namespace VerShared

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {V : VerShared R laws}
variable {C : Type} [Fintype C] [LinearOrder C]

/-- Reindexings lift to coloured factors along corresponding colours. -/
theorem reidx_lift {F G : Factor (Fin V.pieces) V.SiteVar} (e : Fin G.len ≃ Fin F.len)
    (hv : F.vec = permVecE sitePar e G.vec) (cFc : Fin F.len → C) (cG : Fin G.len → C)
    (hc : ∀ a, cG a = cFc (e a)) :
    (⟨F.len, cFc, liftVec cFc F.vec⟩ : Factor C (C × V.SiteVar)).Reidx (tagPar sitePar)
      ⟨G.len, cG, liftVec cG G.vec⟩ := by
  refine ⟨e, hc, ?_⟩
  show liftVec cFc F.vec = permVecE (tagPar sitePar) e (liftVec cG G.vec)
  rw [liftVec_permVecE, hv]
  congr 1
  funext i
  rw [hc, Equiv.apply_symm_apply]

end VerShared

namespace VerificationData

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {V : VerificationData R laws}
variable {C : Type} [Fintype C] [LinearOrder C]

/-- The colours of a list read on the positions of a word of the same length. -/
def cgetL (cl : List C) {n : ℕ} (h : cl.length = n) : Fin n → C := fun a => cl.get (Fin.cast h.symm a)

end VerificationData

namespace VerShared

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {V : VerShared R laws}
variable {C : Type} [Fintype C] [LinearOrder C]
open VerificationData (cgetL)

/-- Reading the colours of a concatenation. -/
theorem cgetL_append (cl cl' : List C) {W W' : List (Fin V.pieces)} (h : cl.length = W.length)
    (h' : cl'.length = W'.length) (h'' : (cl ++ cl').length = (W ++ W').length)
    (a : Fin (W ++ W').length) :
    cgetL (cl ++ cl') h'' a = Fin.append (cgetL cl h) (cgetL cl' h') (finCongr List.length_append a) := by
  obtain ⟨i, hi⟩ := a
  by_cases hiW : i < W.length
  · have e : finCongr (List.length_append (as := W) (bs := W')) ⟨i, hi⟩ = Fin.castAdd W'.length ⟨i, hiW⟩ :=
      Fin.ext rfl
    rw [e, Fin.append_left]
    simp only [cgetL, List.get_eq_getElem, Fin.val_cast]
    exact List.getElem_append_left (by omega)
  · have hiW' : i - W.length < W'.length := by simp at hi; omega
    have e : finCongr (List.length_append (as := W) (bs := W')) ⟨i, hi⟩ =
        Fin.natAdd W.length ⟨i - W.length, hiW'⟩ := Fin.ext (by simp; omega)
    rw [e, Fin.append_right]
    simp only [cgetL, List.get_eq_getElem, Fin.val_cast]
    rw [List.getElem_append_right (by omega)]
    congr 1
    omega

end VerShared

namespace VerificationData
open VerShared (cgetL_append reidx_lift sitePar)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {V : VerificationData R laws}
variable {C : Type} [Fintype C] [LinearOrder C]

/-- **The tensor product of coloured states** is the coloured state of the concatenation. -/
theorem cF_tensor {W W' : List (Fin V.pieces)} (cl cl' : List C) (h : cl.length = W.length)
    (h' : cl'.length = W'.length) (h'' : (cl ++ cl').length = (W ++ W').length)
    (f : V.NMor [] W) (g : V.NMor [] W') :
    ((cF (cgetL cl h) f).tensor (cF (cgetL cl' h') g)).Reidx (tagPar sitePar)
      (cF (W := W ++ W') (cgetL (cl ++ cl') h'') (f.tensor g)) := by
  have hv : ((stFactor f).tensor (stFactor g)).vec =
      permVecE sitePar (finCongr List.length_append) (stVec (V := V) (U := W ++ W') (f.tensor g)) := by
    show tensorVec (stVec f) (stVec g) = _
    funext u
    rw [permVecE_apply_of_strictMono (strictMono_finCongr _), stVec_tensor]
    simp only [Equiv.apply_symm_apply]
  have h1 := reidx_lift (F := (stFactor f).tensor (stFactor g)) (G := stFactor (V := V) (U := W ++ W')
    (f.tensor g)) (finCongr List.length_append) hv (Fin.append (cgetL cl h) (cgetL cl' h')) (cgetL (cl ++ cl') h'')
    (fun a => cgetL_append cl cl' h h' h'' a)
  have h2 : (cF (cgetL cl h) f).tensor (cF (cgetL cl' h') g) =
      (⟨((stFactor f).tensor (stFactor g)).len, Fin.append (cgetL cl h) (cgetL cl' h'),
        liftVec (Fin.append (cgetL cl h) (cgetL cl' h')) ((stFactor f).tensor (stFactor g)).vec⟩ :
          Factor C (C × V.SiteVar)) := by
    simp only [cF, Factor.tensor, liftVec_tensor]
  rw [h2]
  exact h1

/-- The coloured factor of the unit. -/
theorem cF_unit_reidx :
    (Factor.unit C (C × V.SiteVar)).Reidx (tagPar sitePar) (cF (W := []) Fin.elim0 (NMor.id V [])) := by
  obtain ⟨e, -, hv⟩ := unit_reidx (V := V)
  have h1 := reidx_lift (C := C) (F := Factor.unit (Fin V.pieces) V.SiteVar) (G := stFactor (NMor.id V [])) e hv
    Fin.elim0 Fin.elim0 (fun a => a.elim0)
  have h2 : Factor.unit C (C × V.SiteVar) = ⟨0, Fin.elim0, liftVec Fin.elim0 (fun _ => (1 : ℂ))⟩ := by
    simp only [Factor.unit]
    congr 1
  rw [h2]
  exact h1

/-! ## Exponent products of coloured generators -/

variable {letterOf : C → Fin V.pieces}

/-- The repeated colours have length `|c| · k`. -/
theorem length_repColours (c : List C) : ∀ k, (repColours c k).length = c.length * k
  | 0 => rfl
  | k + 1 => by rw [repColours, List.length_append, length_repColours c k]; ring

end VerificationData

namespace VerShared

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {V : VerShared R laws}
variable {C : Type} [Fintype C] [LinearOrder C]
variable {letterOf : C → Fin V.pieces}

/-- The repeated word has length `|w| · k`. -/
theorem length_repWord (w : List (Fin V.pieces)) : ∀ k, (repWord w k).length = w.length * k
  | 0 => rfl
  | k + 1 => by rw [repWord, List.length_append, length_repWord w k]; ring

end VerShared

namespace VerificationData
open VerShared (eFun length_repWord repWord sitePar)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {V : VerificationData R laws}
variable {C : Type} [Fintype C] [LinearOrder C]
variable {letterOf : C → Fin V.pieces}

/-- The colour list of a generator has the length of its word. -/
theorem length_ofFn_colour (g : V.ColouredGen C letterOf) : (List.ofFn g.colour).length = g.word.length :=
  List.length_ofFn

/-- The repeated colours of a generator have the length of its repeated word. -/
theorem length_repColours_gen (g : V.ColouredGen C letterOf) (k : ℕ) :
    (repColours (List.ofFn g.colour) k).length = (repWord g.word k).length := by
  rw [length_repColours, length_repWord, length_ofFn_colour]

/-- The expanded colours have the length of the expanded word. -/
theorem length_expColours : ∀ (gs : List (V.ColouredGen C letterOf)) (ks : List ℕ),
    (expColours gs ks).length = (expWord gs ks).length
  | g :: gs, k :: ks => by
    rw [expColours, expWord, List.length_append, List.length_append, length_repColours_gen,
      length_expColours gs ks]
  | [], _ => rfl
  | _ :: _, [] => rfl

/-- The coloured factor of a coloured generator. -/
def genFactor (g : V.ColouredGen C letterOf) : Factor C (C × V.SiteVar) :=
  cF (cgetL (List.ofFn g.colour) (length_ofFn_colour g)) g.state

/-- The repeated factor of a generator, reindexed. -/
theorem repF_reidxC (g : V.ColouredGen C letterOf) : ∀ k,
    (repF _ _ (genFactor g) k).Reidx (tagPar sitePar)
      (cF (cgetL (repColours (List.ofFn g.colour) k) (length_repColours_gen g k)) (repState V g.state k))
  | 0 => cF_unit_reidx.trans (by
      have : (cgetL (repColours (List.ofFn g.colour) 0) (length_repColours_gen g 0) :
          Fin (repWord g.word 0).length → C) = Fin.elim0 := funext fun i => i.elim0
      rw [this]
      exact Factor.Reidx.refl _)
  | k + 1 => ((Factor.Reidx.refl _).tensor (repF_reidxC g k)).trans (cF_tensor _ _ _ _ _ _ _)

/-- The expanded factor of generators, reindexed. -/
theorem expF_reidxC : ∀ (gs : List (V.ColouredGen C letterOf)) (ks : List ℕ),
    (expF _ _ (gs.map genFactor) ks).Reidx (tagPar sitePar)
      (cF (cgetL (expColours gs ks) (length_expColours gs ks)) (expState V gs ks))
  | g :: gs, k :: ks => ((repF_reidxC g k).tensor (expF_reidxC gs ks)).trans (cF_tensor _ _ _ _ _ _ _)
  | [], ks => by
    have : (cgetL (expColours ([] : List (V.ColouredGen C letterOf)) ks) (length_expColours [] ks) :
        Fin (expWord ([] : List (V.ColouredGen C letterOf)) ks).length → C) = Fin.elim0 :=
      funext fun i => i.elim0
    simp only [List.map_nil, expF, expState]
    rw [this]
    exact cF_unit_reidx
  | g :: gs, [] => by
    have : (cgetL (expColours (g :: gs) []) (length_expColours (g :: gs) []) :
        Fin (expWord (g :: gs) []).length → C) = Fin.elim0 :=
      funext fun i => i.elim0
    simp only [List.map_cons, expF, expState]
    rw [this]
    exact cF_unit_reidx

/-- The letter of each expanded colour is the letter of the expanded word at that position. -/
theorem letterOf_expColours (gs : List (V.ColouredGen C letterOf)) (ks : List ℕ)
    (a : Fin (expWord gs ks).length) :
    letterOf (cgetL (expColours gs ks) (length_expColours gs ks) a) = (expWord gs ks).get a := by
  have h := map_expColours gs ks
  simp only [cgetL, List.get_eq_getElem, Fin.val_cast]
  rw [← List.getElem_map letterOf]
  · exact List.getElem_of_eq h _
  · simp [length_expColours]

/-! ## Colour-preserving routings -/

/-- The exponent products routed to a word along colour-preserving bijections of positions. -/
def routedSetC (gs : List (V.ColouredGen C letterOf)) (U : List (Fin V.pieces)) (cls : Fin U.length → C) :
    Set (V.NMor [] U) :=
  {ψ | ∃ ks : List ℕ, ks.length = gs.length ∧ (∀ k ∈ ks, k ≤ U.length) ∧
    ∃ (e : Fin (expWord gs ks).length ≃ Fin U.length) (φ : V.NMor (expWord gs ks) U),
      (∀ a, cgetL (expColours gs ks) (length_expColours gs ks) a = cls (e a)) ∧ ConjBy φ (eFun e) ∧
        ψ = φ.comp (expState V gs ks)}

/-- The placed set is contained in the coloured placed set. -/
theorem placedSet_subsetC (gs : List (V.ColouredGen C letterOf)) (U : List (Fin V.pieces))
    (cls : Fin U.length → C) (hcls : ∀ i, letterOf (cls i) = U.get i) :
    placedSet (tagPar sitePar) (gs.map genFactor) U.length cls ⊆
      (fun ψ : V.NMor [] U => liftVec cls (stVec ψ)) '' routedSetC gs U cls := by
  rintro _ ⟨ks, hlen, hks, e₀, hc₀, rfl⟩
  obtain ⟨e₁, hc₁, hv₁⟩ := expF_reidxC gs ks
  let e : Fin (expWord gs ks).length ≃ Fin U.length := e₁.trans e₀
  have hcol : ∀ a, cgetL (expColours gs ks) (length_expColours gs ks) a = cls (e a) :=
    fun a => (hc₁ a).trans (hc₀ _)
  have hlet : ∀ a, (expWord gs ks).get a = U.get (e a) := fun a => by
    rw [← letterOf_expColours, hcol, hcls]
  obtain ⟨φ, -, hφ⟩ := exists_routeMor e hlet
  refine ⟨φ.comp (expState V gs ks), ⟨ks, by simpa using hlen, hks, e, φ, hcol, hφ, rfl⟩, ?_⟩
  show liftVec cls (stVec (φ.comp (expState V gs ks))) = permVecE (tagPar sitePar) e₀ (expF _ _ _ ks).vec
  rw [hv₁, permVecE_trans]
  show liftVec cls _ = permVecE (tagPar sitePar) e (liftVec _ (stVec (expState V gs ks)))
  rw [liftVec_permVecE, stVec_comp_of_conjBy e hlet hφ]
  congr 1
  funext i
  rw [hcol, Equiv.apply_symm_apply]

end VerificationData

end SymPlGH.Evaluation.Odd.Record
