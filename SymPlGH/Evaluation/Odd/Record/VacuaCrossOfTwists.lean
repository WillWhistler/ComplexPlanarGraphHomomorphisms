module

public import SymPlGH.Evaluation.Odd.Record.VacuaCableNatural
public import SymPlGH.Evaluation.Odd.Record.VacuaCrossOfLetters
public import SymPlGH.Evaluation.Odd.Record.Wire.WireVacua
public import SymPlGH.Evaluation.Odd.Record.Slot.SlotReadings
public import SymPlGH.Evaluation.Odd.Record.Slot.SlotTwistCorners
public import SymPlGH.Evaluation.Odd.Record.Whole.WholeLiftVacuaSlots

/-!
# The crossing laws of the host of the cell from the naturality of the base cable (Lemmas 13.27 and 15.16)

Lemmas 13.27, 15.16 and 15.17 (the slot arrows act on the maps
by conjugation, so the laws at a position are the laws at the base twisted).

The slot twist carries the naturality of a cable for a map to the naturality of the twisted cable for the twisted
map (`cabNatO_otwist`). When the projection and the passages of a host at every position are the slot twists of
those at the base (`WireCell` with a presentation by twists), the naturality of the cable at a position `v` for a map
`φ` is the naturality of the base cable for the twist of `φ` back by the move of `v`
(`WireCell.cabNat_of_base`). The naturality of the base cable for the twists back of the projections, the block cuts
and the passages of every position, with the involutivity of the crossings, give the crossing
laws and the passage of the crossings through the passages (`WireCell.crossLaws_of_base`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory
open PlanarCounting.Statement (ExactFieldPresentation)

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

section Twist

variable {h : List (Fin R.letters)} {e : R.OMap h h} {pass : ∀ c, R.OMap (h ++ [c]) ([c] ++ h)}

/-- **Naturality of the cable as an equation of opened maps.** -/
theorem cabNat_iff_omap (he : R.OBimod laws e) (hp : ∀ c, R.OBimod laws (pass c)) {x y : List (Fin R.letters)}
    {ψ : R.OMap x y} (hψ : R.OBimod laws ψ) :
    CabNat (h := (⟨h⟩ : WordCat laws)) (wordRd laws e) (fun c => wordRd laws (pass c)) (wordRd laws ψ) ↔
      ocomp laws (letterCable laws e pass y) (otensor laws (oid laws h) ψ) =
        ocomp laws (otensor laws ψ (oid laws h)) (letterCable laws e pass x) := by
  have hy := obimod_letterCable laws he hp y
  have hx := obimod_letterCable laws he hp x
  have hl := obimod_otensor (obimod_oid laws h) hψ
  have hr := obimod_otensor hψ (obimod_oid laws h)
  constructor
  · intro n
    apply wordRd_injective laws (obimod_ocomp hy hl) (obimod_ocomp hr hx)
    rw [wordRd_ocomp laws hl hy, wordRd_ocomp laws hx hr, wordRd_otensor laws (obimod_oid laws h) hψ,
      wordRd_otensor laws hψ (obimod_oid laws h), wordRd_oid, wordRd_letterCable laws he hp,
      wordRd_letterCable laws he hp, MonoidalCategory.id_tensorHom, MonoidalCategory.tensorHom_id]
    exact n
  · intro n
    have m := congrArg (wordRd laws) n
    rw [wordRd_ocomp laws hl hy, wordRd_ocomp laws hx hr, wordRd_otensor laws (obimod_oid laws h) hψ,
      wordRd_otensor laws hψ (obimod_oid laws h), wordRd_oid, wordRd_letterCable laws he hp,
      wordRd_letterCable laws he hp, MonoidalCategory.id_tensorHom, MonoidalCategory.tensorHom_id] at m
    exact m

/-- **The slot twist carries the naturality of a cable to the twisted cable and the twisted map.** -/
theorem cabNatO_otwist (g : R.Perms) (he : R.OBimod laws e) (hp : ∀ c, R.OBimod laws (pass c))
    {x y : List (Fin R.letters)} {ψ : R.OMap x y} (hψ : R.OBimod laws ψ)
    (n : CabNat (h := (⟨h⟩ : WordCat laws)) (wordRd laws e) (fun c => wordRd laws (pass c)) (wordRd laws ψ)) :
    CabNat (h := (⟨h⟩ : WordCat laws)) (wordRd laws (otwist laws g e)) (fun c => wordRd laws (otwist laws g (pass c)))
      (wordRd laws (otwist laws g ψ)) := by
  have he' := obimod_otwist laws g he
  have hp' := fun c => obimod_otwist laws g (hp c)
  rw [cabNat_iff_omap he' hp' (obimod_otwist laws g hψ)]
  have m := congrArg (otwist laws g) ((cabNat_iff_omap he hp hψ).1 n)
  rw [otwist_ocomp laws g (obimod_letterCable laws he hp y).1, otwist_ocomp laws g
      (obimod_otensor hψ (obimod_oid laws h)).1, otwist_otensor, otwist_otensor, otwist_oid,
    otwist_letterCable, otwist_letterCable] at m
  exact m

end Twist

namespace WireCell

variable {C : WireCell laws} {e₀ : R.OMap C.host C.host} {pass₀ : ∀ c, R.OMap (C.host ++ [c]) ([c] ++ C.host)}
  (sh : C.V → R.Perms)

/-- **The naturality of the base cable**: an opened map whose reading is natural for the cable of the passages of the
base. -/
abbrev BaseNat (e₀ : R.OMap C.host C.host) (pass₀ : ∀ c, R.OMap (C.host ++ [c]) ([c] ++ C.host))
    {x y : List (Fin R.letters)} (ψ : R.OMap x y) : Prop :=
  CabNat (h := (⟨C.host⟩ : WordCat laws)) (wordRd laws e₀) (fun c => wordRd laws (pass₀ c)) (wordRd laws ψ)

variable {sh}

/-- **The naturality of the cable at a position for a map is the naturality of the base cable for its twist back.** -/
theorem cabNat_of_base (he₀ : R.OBimod laws e₀) (hp₀ : ∀ c, R.OBimod laws (pass₀ c))
    (he : ∀ v, C.e v = otwist laws (sh v) e₀) (hpp : ∀ v c, C.pass v c = otwist laws (sh v) (pass₀ c)) (v : C.V)
    {x y : List (Fin R.letters)} {φ : R.OMap x y} (hφ : R.OBimod laws φ)
    (n : BaseNat (C := C) e₀ pass₀ (otwist laws (sh v)⁻¹ φ)) :
    CabNat (h := (⟨C.host⟩ : WordCat laws)) (C.vacua.rE v) (fun c => C.vacua.rP v c) (wordRd laws φ) := by
  have t := cabNatO_otwist (sh v) he₀ hp₀ (obimod_otwist laws _ hφ) n
  rw [otwist_otwist_inv laws _ hφ.1] at t
  have e1 : C.vacua.rE v = wordRd laws (otwist laws (sh v) e₀) := by
    show wordRd laws (C.e v) = _
    rw [he]
  have e2 : (fun c => C.vacua.rP v c) = fun c => wordRd laws (otwist laws (sh v) (pass₀ c)) := by
    funext c
    show wordRd laws (C.pass v c) = _
    rw [hpp]
  rw [e1, e2]
  exact t

/-- **The crossing laws and the letter laws of the host of the cell from the naturality of the base cable**
(Lemmas 13.27 and 15.16): for a host whose projections and passages are the slot twists of those at the base,
with the range laws of its vacua and the laws of the passages through the letters other than the braid relation, the
naturality of the base cable for the twists back of the projections, block cuts and passages at every position, with
the involutivity of the crossings at all pairs of positions. -/
theorem crossLaws_of_base (he₀ : R.OBimod laws e₀) (hp₀ : ∀ c, R.OBimod laws (pass₀ c))
    (he : ∀ v, C.e v = otwist laws (sh v) e₀)
    (hpp : ∀ v c, C.pass v c = otwist laws (sh v) (pass₀ c))
    (hrange : ∀ v, C.vacua.RangeSupp v)
    (pass_supp : ∀ c v, (C.vacua.rE v ▷ (⟨[c]⟩ : WordCat laws)) ≫ C.vacua.rP v c ≫
      ((⟨[c]⟩ : WordCat laws) ◁ C.vacua.rE v) = C.vacua.rP v c)
    (pass_unitary : ∀ c v, C.vacua.rP v c ≫ (wordDagger laws).adjoint (C.vacua.rP v c) =
      C.vacua.rE v ▷ (⟨[c]⟩ : WordCat laws))
    (pass_unitary' : ∀ c v, (wordDagger laws).adjoint (C.vacua.rP v c) ≫ C.vacua.rP v c =
      (⟨[c]⟩ : WordCat laws) ◁ C.vacua.rE v)
    (pass_mul : ∀ c v, (C.vacua.rM v ▷ (⟨[c]⟩ : WordCat laws)) ≫ C.vacua.rP v c =
      (α_ (C.vacua.rH v) (C.vacua.rH v) (⟨[c]⟩ : WordCat laws)).hom ≫ (C.vacua.rH v ◁ C.vacua.rP v c) ≫
        (α_ (C.vacua.rH v) (⟨[c]⟩ : WordCat laws) (C.vacua.rH v)).inv ≫ (C.vacua.rP v c ▷ C.vacua.rH v) ≫
          (α_ (⟨[c]⟩ : WordCat laws) (C.vacua.rH v) (C.vacua.rH v)).hom ≫ ((⟨[c]⟩ : WordCat laws) ◁ C.vacua.rM v))
    (pass_unit : ∀ c v, (C.vacua.rU v ▷ (⟨[c]⟩ : WordCat laws)) ≫ C.vacua.rP v c =
      (λ_ (⟨[c]⟩ : WordCat laws)).hom ≫ (ρ_ (⟨[c]⟩ : WordCat laws)).inv ≫ ((⟨[c]⟩ : WordCat laws) ◁ C.vacua.rU v))
    (pass_cut : ∀ c v i, (C.vacua.rQ v i ▷ (⟨[c]⟩ : WordCat laws)) ≫ C.vacua.rP v c =
      C.vacua.rP v c ≫ ((⟨[c]⟩ : WordCat laws) ◁ C.vacua.rQ v i))
    (hnE : ∀ v w, BaseNat (C := C) e₀ pass₀ (otwist laws (sh v)⁻¹ (C.e w)))
    (hnQ : ∀ v w j, BaseNat (C := C) e₀ pass₀ (otwist laws (sh v)⁻¹ (C.Q w j)))
    (hnP : ∀ v w c, BaseNat (C := C) e₀ pass₀ (otwist laws (sh v)⁻¹ (C.pass w c)))
    (hinv : ∀ v w, C.vacua.rX v w ≫ C.vacua.rX w v = C.vacua.rE v ⊗ₘ C.vacua.rE w) :
    C.vacua.CrossLaws ∧ C.vacua.LetterLaws := by
  have hL : C.vacua.LetterLaws :=
    { pass_supp := pass_supp
      pass_unitary := pass_unitary
      pass_unitary' := pass_unitary'
      pass_mul := pass_mul
      pass_unit := pass_unit
      pass_braid := fun c v w => RecordVacua.pass_braid_of_cabNat (X := C.vacua) (hrange v).e_idem
        (fun c => pass_supp c v) (hrange w).e_idem (pass_supp c w)
        (cabNat_of_base he₀ hp₀ he hpp v (C.obimod_pass w c) (hnP v w c))
      pass_cut := pass_cut }
  refine ⟨RecordVacua.crossLaws_of_ranges hrange hL hinv (fun v w j => ?_)
    (fun v w => cabNat_of_base he₀ hp₀ he hpp v (C.obimod_e w) (hnE v w)), hL⟩
  have hEQ : C.vacua.rE w ≫ C.vacua.rQ w j = C.vacua.rQ w j := by
    have h := congrArg (wordDagger laws).adjoint ((hrange w).Q_supp j)
    rwa [(wordDagger laws).adjoint_comp, (hrange w).Q_adj, (hrange w).e_adj] at h
  exact RecordVacua.cross_cut_right_of_cabNat ((hrange w).Q_supp j) hEQ
    (cabNat_of_base he₀ hp₀ he hpp v (C.obimod_Q w j) (hnQ v w j))

end WireCell

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
