module

public import SymPlGH.Problem.BlackFace.BlackFaceSiteAtomOrder

/-!
# Matching the public site's emitted numeric row

The right row keeps a consecutive pair for each black dart in
the original site order. The left row keeps one flag per original
dart, preserving its original cyclic order and address.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH.Source SymPlGH.TwoSorted

variable (input : PlaneInput)
abbrev BlackFacePrintedSiteOrder.code := publicBlockFaceMap input
open BlackFacePrintedSiteOrder
abbrev BlackFacePrintedSiteOrder.data := numberedExteriorSiteDataProgram.run (numericCheckerboardTables (code input))

/-- The public vertices on both shores. -/
abbrev PublicExteriorSite := Fin input.val.leftVertices ⊕ Fin input.val.rightVertices

/-- The exact original site row in the numbered public map. -/
def checkerboardOriginalSiteRow (v : PublicExteriorSite input) : List (Fin (code input).dartCount) :=
  publicSiteDartRow input.toOrdinaryInput (finSumFinEquiv v)

/-- The emitted site row in the tagged numeric exterior record. -/
def checkerboardPrintedSiteRow (v : PublicExteriorSite input) : List ExteriorSiteFlag :=
  (publicExteriorSiteRowsProgram.run input.toOrdinaryInput)[(finSumFinEquiv v).val]?.getD []

/-- A dart lies in the original row of a site exactly when it is hosted at the site. -/
theorem mem_checkerboardOriginalSiteRow (v : PublicExteriorSite input) (d : Fin (code input).dartCount) :
    d ∈ checkerboardOriginalSiteRow input v ↔ publicBlockFaceHost input d = v :=
  (mem_publicSiteDartRow input.toOrdinaryInput (finSumFinEquiv v) d).trans
    (Equiv.symm_apply_eq finSumFinEquiv).symm

/-- The original row of a site has no repeated darts. -/
theorem checkerboardOriginalSiteRow_nodup (v : PublicExteriorSite input) :
    (checkerboardOriginalSiteRow input v).Nodup :=
  publicSiteDartRow_nodup input.toOrdinaryInput (finSumFinEquiv v)

/-- The printed row of a site is obtained by replacing each dart of its original row with the
    exterior site flags at that dart. -/
theorem checkerboardPrintedSiteRow_exact (v : PublicExteriorSite input) :
    checkerboardPrintedSiteRow input v =
      (checkerboardOriginalSiteRow input v).flatMap
        (fun d => checkerboardExteriorSiteFlagsAt (data input) d.val) := by
  let index : Fin input.toOrdinaryInput.val.vertices := finSumFinEquiv v
  let sites := fun u : Fin input.toOrdinaryInput.val.vertices =>
    (publicSiteDartRow input.toOrdinaryInput u).flatMap (fun d => checkerboardExteriorSiteFlagsAt (data input) d.val)
  have printed : publicExteriorSiteRowsProgram.run input.toOrdinaryInput = List.ofFn sites :=
    publicExteriorSiteRowsProgram_exact input.toOrdinaryInput
  have selected : (List.ofFn sites)[index.val]?.getD [] = sites index := by
    rw [List.getElem?_eq_getElem (by simpa only [List.length_ofFn] using index.isLt),
      Option.getD_some,List.getElem_ofFn]
    exact congrArg sites (Fin.ext rfl)
  exact (congrArg (fun rows : List (List ExteriorSiteFlag) => rows[index.val]?.getD []) printed).trans selected

private theorem flatMap_presentPair {A B : Type} (row : List A) (keep : A → Bool)
    (arm leaf : A → B) :
    row.flatMap (fun d => if keep d then [arm d,leaf d] else []) =
      (row.filter keep).flatMap (fun d => [arm d,leaf d]) := by
  induction row with
  | nil => rfl
  | cons d rest ih =>
    cases present : keep d <;>
      simp only [List.flatMap_cons,List.filter_cons,present,Bool.false_eq_true,ite_false,ite_true,
        List.nil_append,ih]

private theorem flatMap_oneFlag {A B : Type} (row : List A) (emit : A → B) :
    row.flatMap (fun d => [emit d]) = row.map emit := by
  induction row with
  | nil => rfl
  | cons d tail ih => simp only [List.flatMap_cons,List.map_cons,List.singleton_append,ih]

variable (success : (numberedCheckerboardProgram.run (numericCheckerboardTables (code input))).1 = true)

include success in
/-- The printed row of a right vertex lists, for each dart of its original row with the computed
    checkerboard bit set, the arm and then the leaf at that dart. -/
theorem checkerboardPrintedSiteRow_right (v : Fin input.val.rightVertices) :
    checkerboardPrintedSiteRow input (.inr v) =
      ((checkerboardOriginalSiteRow input (.inr v)).filter (computedCheckerboardBit (code input))).flatMap
        (fun d => [checkerboardArmAt input d,checkerboardLeafAt input d]) := by
  rw [checkerboardPrintedSiteRow_exact]
  let row := checkerboardOriginalSiteRow input (.inr v)
  have replace : row.flatMap (fun d => checkerboardExteriorSiteFlagsAt (data input) d.val) =
      row.flatMap (fun d => if computedCheckerboardBit (code input) d
        then [checkerboardArmAt input d,checkerboardLeafAt input d] else []) :=
    List.flatMap_congr (fun d member =>
      public_exterior_right_dart_flags input success d ((mem_checkerboardOriginalSiteRow input _ d).mp member))
  exact replace.trans (flatMap_presentPair row (computedCheckerboardBit (code input))
    (checkerboardArmAt input) (checkerboardLeafAt input))

/-- A left site retains exactly one flag per original dart. -/
def checkerboardLeftSiteFlag (d : Fin (code input).dartCount) : ExteriorSiteFlag :=
  if computedCheckerboardBit (code input) d then checkerboardLeafAt input d else checkerboardArmAt input d

/-- The left site flag map is injective. -/
theorem checkerboardLeftSiteFlag_injective : Function.Injective (checkerboardLeftSiteFlag input) := by
  have old (d : Fin (code input).dartCount) : (checkerboardLeftSiteFlag input d).2.2 = d.val := by
    unfold checkerboardLeftSiteFlag
    split <;> rfl
  intro d e same
  exact Fin.ext ((old d).symm.trans ((congrArg (fun flag : ExteriorSiteFlag => flag.2.2) same).trans (old e)))

include success in
/-- The printed row of a left vertex is its original row with each dart replaced by its left site
    flag. -/
theorem checkerboardPrintedSiteRow_left (v : Fin input.val.leftVertices) :
    checkerboardPrintedSiteRow input (.inl v) =
      (checkerboardOriginalSiteRow input (.inl v)).map (checkerboardLeftSiteFlag input) := by
  rw [checkerboardPrintedSiteRow_exact]
  let row := checkerboardOriginalSiteRow input (.inl v)
  have replace : row.flatMap (fun d => checkerboardExteriorSiteFlagsAt (data input) d.val) =
      row.flatMap (fun d => [checkerboardLeftSiteFlag input d]) := by
    apply List.flatMap_congr
    intro d member
    rw [public_exterior_left_dart_flags input success d ((mem_checkerboardOriginalSiteRow input _ d).mp member)]
    unfold checkerboardLeftSiteFlag
    split <;> rfl
  exact replace.trans (flatMap_oneFlag row (checkerboardLeftSiteFlag input))

end SymPlGH.Record
