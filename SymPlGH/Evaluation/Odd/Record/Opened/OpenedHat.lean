module

public import SymPlGH.Evaluation.Odd.Record.PassageLaws
public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedTensorIso
public import SymPlGH.Evaluation.Odd.Chains.BimHostIso

@[expose] public section

attribute [local simp] Function.swap

/-!
# The reading of the passages of the letter algebras as maps of bimodules

Lemma 13.25 (an opened map is determined by its bimodule map; the tensor rule), Section 15 (the half-passages
of the bundles; the bundle product `X_ ⊗ Y_` is `U_K(X^1 ⊗_K Y^2)` by an actual unitary), Lemma 15.17.

The reading `openedHom` of opened bimodule maps as maps of bimodules over the reference is injective and carries the
composition, the adjoint and the identity to those of `BimCat`, and the opened tensor product to the balanced product
transported along the identifications `openedTensorIso` of the opened words (`ptmap`). So the passage of a word of
letter algebras past a physical letter (`passWord`), its passage past the letter algebra of a piece (`passLetter`)
and the projections of the words (`projWord`) read as the same cables and products of the readings of the passages
and projections (`openedHom_passWord`, `openedHom_passLetter`, `openedHom_projWord`).
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory
open PlanarCounting.Statement (ExactFieldPresentation)

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws)

/-- **The tensor product of maps of opened words**: the balanced product, transported to the joined words. -/
def ptmap {u v u' v' : List (Fin R.letters)} (f : R.openedObj laws u ⟶ R.openedObj laws v)
    (g : R.openedObj laws u' ⟶ R.openedObj laws v') : R.openedObj laws (u ++ u') ⟶ R.openedObj laws (v ++ v') :=
  (R.openedTensorIso laws u u').inv ≫ (f ⊗ₘ g) ≫ (R.openedTensorIso laws v v').hom

/-- A map of opened words transported along equalities of the words. -/
def ocastHom {u v u' v' : List (Fin R.letters)} (hu : u = u') (hv : v = v')
    (f : R.openedObj laws u ⟶ R.openedObj laws v) : R.openedObj laws u' ⟶ R.openedObj laws v' :=
  eqToHom (congrArg (R.openedObj laws) hu.symm) ≫ f ≫ eqToHom (congrArg (R.openedObj laws) hv)

variable {laws}

/-- The parallel map of composites is the composite of the parallel maps. -/
theorem ptmap_comp {u v w u' v' w' : List (Fin R.letters)} (f : R.openedObj laws u ⟶ R.openedObj laws v)
    (f' : R.openedObj laws v ⟶ R.openedObj laws w) (g : R.openedObj laws u' ⟶ R.openedObj laws v')
    (g' : R.openedObj laws v' ⟶ R.openedObj laws w') :
    ptmap laws (f ≫ f') (g ≫ g') = ptmap laws f g ≫ ptmap laws f' g' := by
  simp [ptmap]

/-- The adjoint of a parallel map is the parallel map of the adjoints. -/
theorem adj_ptmap {u v u' v' : List (Fin R.letters)} (f : R.openedObj laws u ⟶ R.openedObj laws v)
    (g : R.openedObj laws u' ⟶ R.openedObj laws v') :
    Chains.BimCat.adj (ptmap laws f g) = ptmap laws (Chains.BimCat.adj f) (Chains.BimCat.adj g) := by
  unfold ptmap
  rw [Chains.BimCat.adj_comp_bim', Chains.BimCat.adj_comp_bim', Chains.BimCat.adj_tensorHom_bim]
  have e1 : Chains.BimCat.adj (R.openedTensorIso laws v v').hom = (R.openedTensorIso laws v v').inv := rfl
  have e2 : Chains.BimCat.adj (R.openedTensorIso laws u u').inv = (R.openedTensorIso laws u u').hom :=
    Chains.BimCat.adj_adj_host _
  rw [e1, e2, Category.assoc]

/-- The bimodule morphism of a transported map is the transported morphism. -/
theorem openedHom_ocast {u v u' v' : List (Fin R.letters)} (hu : u = u') (hv : v = v') {f : R.OMap u v}
    (hf : R.OBimod laws f) :
    R.openedHom laws (ocast R hu hv f) (obimod_ocast hu hv hf) = ocastHom laws hu hv (R.openedHom laws f hf) := by
  subst hu hv
  simp [ocastHom]
  rfl

/-- Equal opened bimodule maps give equal bimodule morphisms. -/
theorem openedHom_congr' {u v : List (Fin R.letters)} {f g : R.OMap u v} (h : f = g) (hf : R.OBimod laws f)
    (hg : R.OBimod laws g) : R.openedHom laws f hf = R.openedHom laws g hg := by
  subst h; rfl

/-- The bimodule morphism of a transported map, with any bimodule proof, is the transported
morphism. -/
theorem openedHom_ocast' {u v u' v' : List (Fin R.letters)} (hu : u = u') (hv : v = v') {f : R.OMap u v}
    (hf : R.OBimod laws f) (hf' : R.OBimod laws (ocast R hu hv f)) :
    R.openedHom laws (ocast R hu hv f) hf' = ocastHom laws hu hv (R.openedHom laws f hf) :=
  openedHom_ocast hu hv hf

/-- The bimodule morphism of a composite is the composite of the morphisms. -/
theorem openedHom_ocomp' {u v w : List (Fin R.letters)} {f : R.OMap u v} {g : R.OMap v w}
    (hf : R.OBimod laws f) (hg : R.OBimod laws g) (hgf : R.OBimod laws (ocomp laws g f)) :
    R.openedHom laws (ocomp laws g f) hgf = R.openedHom laws f hf ≫ R.openedHom laws g hg :=
  R.openedHom_ocomp laws hf hg

/-- The bimodule morphism of a tensor product, with any bimodule proof, is the parallel map of the
morphisms. -/
theorem openedHom_otensor'' {u v u' v' : List (Fin R.letters)} {f : R.OMap u v} {g : R.OMap u' v'}
    (hf : R.OBimod laws f) (hg : R.OBimod laws g) (hfg : R.OBimod laws (otensor laws f g)) :
    R.openedHom laws (otensor laws f g) hfg = ptmap laws (R.openedHom laws f hf) (R.openedHom laws g hg) :=
  R.openedHom_otensor laws hf hg

/-- The bimodule morphism of the identity is the identity. -/
theorem openedHom_oid' (u : List (Fin R.letters)) (h : R.OBimod laws (oid laws u)) :
    R.openedHom laws (oid laws u) h = 𝟙 (R.openedObj laws u) :=
  R.openedHom_oid laws u

variable {p : ℕ} {base : Fin p → Fin R.letters}

variable (laws) in
/-- **The cable of the readings of passages past a physical letter**, letter by letter as `passWord`. -/
def hatPassWord (π : ∀ (a : Fin p) (b : Fin R.letters),
      R.openedObj laws ([base a, R.dual (base a)] ++ [b]) ⟶ R.openedObj laws ([b] ++ [base a, R.dual (base a)]))
    (b : Fin R.letters) :
    ∀ U : List (Fin p), R.openedObj laws (R.jflat base U ++ [b]) ⟶ R.openedObj laws ([b] ++ R.jflat base U)
  | [] => 𝟙 _
  | a :: U => ocastHom laws (by simp [jflat_cons]) (by simp [jflat_cons])
      (ocastHom laws (v' := ([base a, R.dual (base a)] ++ [b]) ++ R.jflat base U) rfl (by simp)
          (ptmap laws (𝟙 (R.openedObj laws [base a, R.dual (base a)])) (hatPassWord π b U)) ≫
        ptmap laws (π a b) (𝟙 (R.openedObj laws (R.jflat base U))))

/-- **The reading of the passage of a word of letter algebras is the cable of the readings.** -/
theorem openedHom_passWord (π : R.Passages base) (hp : ∀ a b, R.OBimod laws (π a b)) (b : Fin R.letters) :
    ∀ U : List (Fin p), R.openedHom laws (passWord laws π b U) (obimod_passWord laws π hp b U) =
      hatPassWord laws (fun a b => R.openedHom laws (π a b) (hp a b)) b U
  | [] => R.openedHom_oid laws [b]
  | a :: U => by
    have ih := openedHom_passWord π hp b U
    have hin : R.OBimod laws (ocomp laws (otensor laws (π a b) (oid laws (R.jflat base U)))
        (ocast R (v' := ([base a, R.dual (base a)] ++ [b]) ++ R.jflat base U) rfl (by simp)
          (otensor laws (oid laws [base a, R.dual (base a)]) (passWord laws π b U)))) :=
      obimod_ocomp (obimod_otensor (hp a b) (obimod_oid laws _))
        (obimod_ocast _ _ (obimod_otensor (obimod_oid laws _) (obimod_passWord laws π hp b U)))
    rw [openedHom_congr' (passWord_cons laws π b a U) (obimod_passWord laws π hp b (a :: U))
      (obimod_ocast _ _ hin)]
    rw [openedHom_ocast' _ _ hin]
    rw [openedHom_ocomp' (obimod_ocast _ _ (obimod_otensor (obimod_oid laws _) (obimod_passWord laws π hp b U)))
      (obimod_otensor (hp a b) (obimod_oid laws _))]
    rw [openedHom_ocast' _ _ (obimod_otensor (obimod_oid laws _) (obimod_passWord laws π hp b U))]
    rw [openedHom_otensor'' (obimod_oid laws _) (obimod_passWord laws π hp b U),
      openedHom_otensor'' (hp a b) (obimod_oid laws _), openedHom_oid', openedHom_oid', ih]
    rfl

variable (laws) in
/-- The product of the readings of projections of the letter algebras along a word, letter by letter as
`projWord`. -/
def hatProjWord (Q : ∀ a : Fin p, R.openedObj laws [base a, R.dual (base a)] ⟶ R.openedObj laws [base a, R.dual (base a)]) :
    ∀ U : List (Fin p), R.openedObj laws (R.jflat base U) ⟶ R.openedObj laws (R.jflat base U)
  | [] => 𝟙 _
  | a :: U => ocastHom laws (jflat_cons base a U).symm (jflat_cons base a U).symm (ptmap laws (Q a) (hatProjWord Q U))

/-- **The reading of the projection of a word is the product of the readings.** -/
theorem openedHom_projWord (Q : R.LetterProjections base) (hQ : ∀ a, R.OBimod laws (Q a)) :
    ∀ U : List (Fin p), R.openedHom laws (projWord laws Q U) (obimod_projWord laws Q hQ U) =
      hatProjWord laws (fun a => R.openedHom laws (Q a) (hQ a)) U
  | [] => R.openedHom_oid laws []
  | a :: U => by
    have e : projWord laws Q (a :: U) = ocast R (jflat_cons base a U).symm
        (jflat_cons base a U).symm (otensor laws (Q a) (projWord laws Q U)) := rfl
    rw [openedHom_congr' e (obimod_projWord laws Q hQ (a :: U))
      (obimod_ocast _ _ (obimod_otensor (hQ a) (obimod_projWord laws Q hQ U)))]
    rw [openedHom_ocast' _ _ (obimod_otensor (hQ a) (obimod_projWord laws Q hQ U)),
      openedHom_otensor'' (hQ a) (obimod_projWord laws Q hQ U), openedHom_projWord Q hQ U]
    rfl

variable (laws) in
/-- The compression of a map of words by the products of readings of projections. -/
def hatCompress (Q : ∀ a : Fin p, R.openedObj laws [base a, R.dual (base a)] ⟶ R.openedObj laws [base a, R.dual (base a)])
    {U V : List (Fin p)} (f : R.openedObj laws (R.jflat base U) ⟶ R.openedObj laws (R.jflat base V)) :
    R.openedObj laws (R.jflat base U) ⟶ R.openedObj laws (R.jflat base V) :=
  hatProjWord laws Q U ≫ f ≫ hatProjWord laws Q V

/-- **The reading of a compression.** -/
theorem openedHom_compress (Q : R.LetterProjections base) (hQ : ∀ a, R.OBimod laws (Q a)) {U V : List (Fin p)}
    {f : R.OMap (R.jflat base U) (R.jflat base V)} (hf : R.OBimod laws f) (hc : R.OBimod laws (compress laws Q f)) :
    R.openedHom laws (compress laws Q f) hc =
      hatCompress laws (fun a => R.openedHom laws (Q a) (hQ a)) (R.openedHom laws f hf) := by
  have e : compress laws Q f = ocomp laws (projWord laws Q V) (ocomp laws f (projWord laws Q U)) := rfl
  rw [openedHom_congr' e hc (obimod_ocomp (obimod_projWord laws Q hQ V) (obimod_ocomp hf (obimod_projWord laws Q hQ U)))]
  rw [openedHom_ocomp' (obimod_ocomp hf (obimod_projWord laws Q hQ U)) (obimod_projWord laws Q hQ V),
    openedHom_ocomp' (obimod_projWord laws Q hQ U) hf, openedHom_projWord Q hQ, openedHom_projWord Q hQ]
  simp only [hatCompress, Category.assoc]

variable (laws) in
/-- **The symmetry of two letter algebras by cabling the readings**, as `RecordDatum.symm`. -/
def hatSymm (π : ∀ (a : Fin p) (b : Fin R.letters),
      R.openedObj laws ([base a, R.dual (base a)] ++ [b]) ⟶ R.openedObj laws ([b] ++ [base a, R.dual (base a)]))
    (a c : Fin p) : R.openedObj laws (R.jflat base [a, c]) ⟶ R.openedObj laws (R.jflat base [c, a]) :=
  ocastHom laws (by simp [jflat]) (by simp [jflat])
    (ocastHom laws (v' := [base c] ++ ([base a, R.dual (base a)] ++ [R.dual (base c)])) rfl (by simp)
        (ptmap laws (π a (base c)) (𝟙 (R.openedObj laws [R.dual (base c)]))) ≫
      ptmap laws (𝟙 (R.openedObj laws [base c])) (π a (R.dual (base c))))

/-- **The reading of the symmetry by cabling.** -/
theorem openedHom_symm (π : R.Passages base) (hp : ∀ a b, R.OBimod laws (π a b)) (a c : Fin p)
    (hs : R.OBimod laws (RecordDatum.symm laws π a c)) :
    R.openedHom laws (RecordDatum.symm laws π a c) hs =
      hatSymm laws (fun a b => R.openedHom laws (π a b) (hp a b)) a c := by
  have hin : R.OBimod laws (ocomp laws (otensor laws (oid laws [base c]) (π a (R.dual (base c))))
      (ocast R (v' := [base c] ++ ([base a, R.dual (base a)] ++ [R.dual (base c)])) rfl (by simp)
        (otensor laws (π a (base c)) (oid laws [R.dual (base c)])))) :=
    obimod_ocomp (obimod_otensor (obimod_oid laws _) (hp a _))
      (obimod_ocast _ _ (obimod_otensor (hp a _) (obimod_oid laws _)))
  have e : RecordDatum.symm laws π a c = ocast R (by simp [jflat]) (by simp [jflat])
      (ocomp laws (otensor laws (oid laws [base c]) (π a (R.dual (base c))))
        (ocast R (v' := [base c] ++ ([base a, R.dual (base a)] ++ [R.dual (base c)])) rfl (by simp)
          (otensor laws (π a (base c)) (oid laws [R.dual (base c)])))) := rfl
  rw [openedHom_congr' e hs (obimod_ocast _ _ hin)]
  rw [openedHom_ocast' _ _ hin,
    openedHom_ocomp' (obimod_ocast _ _ (obimod_otensor (hp a _) (obimod_oid laws _)))
      (obimod_otensor (obimod_oid laws _) (hp a _)),
    openedHom_ocast' _ _ (obimod_otensor (hp a _) (obimod_oid laws _)),
    openedHom_otensor'' (hp a _) (obimod_oid laws _), openedHom_otensor'' (obimod_oid laws _) (hp a _),
    openedHom_oid', openedHom_oid']
  rfl

variable (laws) in
/-- **The passage of a word past the letter algebra of a piece by the cables of the readings**, as
`passLetter`. -/
def hatPassLetter (π : ∀ (a : Fin p) (b : Fin R.letters),
      R.openedObj laws ([base a, R.dual (base a)] ++ [b]) ⟶ R.openedObj laws ([b] ++ [base a, R.dual (base a)]))
    (c : Fin p) (U : List (Fin p)) :
    R.openedObj laws (R.jflat base U ++ [base c, R.dual (base c)]) ⟶
      R.openedObj laws ([base c, R.dual (base c)] ++ R.jflat base U) :=
  ocastHom laws (by simp) (by simp)
    (ocastHom laws rfl (List.append_assoc [base c] (R.jflat base U) [R.dual (base c)])
        (ptmap laws (hatPassWord laws π (base c) U) (𝟙 (R.openedObj laws [R.dual (base c)]))) ≫
      ptmap laws (𝟙 (R.openedObj laws [base c])) (hatPassWord laws π (R.dual (base c)) U))

/-- **The reading of the passage past the letter algebra of a piece.** -/
theorem openedHom_passLetter (π : R.Passages base) (hp : ∀ a b, R.OBimod laws (π a b)) (c : Fin p)
    (U : List (Fin p)) (h : R.OBimod laws (passLetter laws π c U)) :
    R.openedHom laws (passLetter laws π c U) h =
      hatPassLetter laws (fun a b => R.openedHom laws (π a b) (hp a b)) c U := by
  have hin : R.OBimod laws (ocomp laws (otensor laws (oid laws [base c]) (passWord laws π (R.dual (base c)) U))
      (ocast R rfl (List.append_assoc [base c] (R.jflat base U) [R.dual (base c)])
        (otensor laws (passWord laws π (base c) U) (oid laws [R.dual (base c)])))) :=
    obimod_passTwo π hp (base c) U
  have e : passLetter laws π c U = ocast R (by simp) (by simp)
      (ocomp laws (otensor laws (oid laws [base c]) (passWord laws π (R.dual (base c)) U))
        (ocast R rfl (List.append_assoc [base c] (R.jflat base U) [R.dual (base c)])
          (otensor laws (passWord laws π (base c) U) (oid laws [R.dual (base c)])))) := rfl
  rw [openedHom_congr' e h (obimod_ocast _ _ hin)]
  rw [openedHom_ocast' _ _ hin,
    openedHom_ocomp' (obimod_ocast _ _ (obimod_otensor (obimod_passWord laws π hp _ U) (obimod_oid laws _)))
      (obimod_otensor (obimod_oid laws _) (obimod_passWord laws π hp _ U)),
    openedHom_ocast' _ _ (obimod_otensor (obimod_passWord laws π hp _ U) (obimod_oid laws _)),
    openedHom_otensor'' (obimod_passWord laws π hp _ U) (obimod_oid laws _),
    openedHom_otensor'' (obimod_oid laws _) (obimod_passWord laws π hp _ U), openedHom_oid', openedHom_oid',
    openedHom_passWord π hp, openedHom_passWord π hp]
  rfl

/-- **A map of words passes the physical letters when its reading passes the cables of the readings.** -/
theorem passNatural_of_hat (π : R.Passages base) (hp : ∀ a b, R.OBimod laws (π a b)) {U V : List (Fin p)}
    {f : R.OMap (R.jflat base U) (R.jflat base V)} (hf : R.OBimod laws f)
    (h : ∀ b, ptmap laws (R.openedHom laws f hf) (𝟙 (R.openedObj laws [b])) ≫
        hatPassWord laws (fun a b => R.openedHom laws (π a b) (hp a b)) b V =
      hatPassWord laws (fun a b => R.openedHom laws (π a b) (hp a b)) b U ≫
        ptmap laws (𝟙 (R.openedObj laws [b])) (R.openedHom laws f hf)) :
    R.PassNatural laws π f := by
  intro b
  apply R.openedHom_injective laws (obimod_ocomp (obimod_passWord laws π hp b V) (obimod_otensor hf (obimod_oid laws _)))
    (obimod_ocomp (obimod_otensor (obimod_oid laws _) hf) (obimod_passWord laws π hp b U))
  rw [openedHom_ocomp' (obimod_otensor hf (obimod_oid laws _)) (obimod_passWord laws π hp b V),
    openedHom_ocomp' (obimod_passWord laws π hp b U) (obimod_otensor (obimod_oid laws _) hf),
    openedHom_otensor'' hf (obimod_oid laws _), openedHom_otensor'' (obimod_oid laws _) hf, openedHom_oid',
    openedHom_passWord π hp, openedHom_passWord π hp]
  exact h b

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
