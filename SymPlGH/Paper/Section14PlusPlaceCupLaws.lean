module

public import SymPlGH.Paper.Section14PlusRotateNodeSim
public import SymPlGH.Paper.Section14PlusDetachedForestCore

/-!
# A cup placed in a front moves out of the disc (proof of Lemma 14.36, with Lemma 14.43): the laws

A cup placed at the position `n` of the front `F` of a disc (`frontCup`, written out as `cupAtC`) is pushed into the
family of discs by `Disc.insertCup`. The summed terms at the unit follow the identities of `Disc.term_insertCup`, read
as codings into (`CodesTo`):

* `wordsX_flatten`: a composite of typed parts expands between its strings read as letters of the datum;
* `CupFacts`: the cups of the expansion act trivially on the register at every lift and keep the permutation of their
  words; then so do the cups of strings (`cupPorts_regTrivial`) and the cups placed in a front;
* the laws of a cup at the start and at the end of a front, in the first and in the second factor of a juxtaposition,
  beside an identity, and past a pairing (two parts without variables on disjoint strings).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Composite SymPlGH.Evaluation.Odd.Record

open scoped Kronecker

attribute [local instance] Classical.propDecidable

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram) {d : ℕ} {Dt : PTData P.R.signature d}
  {X : CompressedExpansion P.R.signature}

/-! ## The words of a composite of typed parts -/

/-- **The words of the expansions of a compressed expression.** -/
def WordsX (X : CompressedExpansion P.R.signature) (c : CExpr P.R.signature) (u₀ v₀ : List (Fin P.R.letters)) : Prop :=
  ∀ (u v : List (Fin P.R.letters)) (e : Expr P.R.signature u v) (ps : List ℕ),
    CExpr.expandVars X (Cat.plusProgram ws) c = some (⟨u, v, e⟩, ps) → u = u₀ ∧ v = v₀

theorem portLettersX_leaf_listed {w : Word} (h : Cat.Listed w) :
    portLettersX Cat ws X (Section14Composite.leafPorts Cat ws w) = w.map X.letterOf := by
  unfold portLettersX
  rw [pws_leafPorts w h]

/-- **The words of the identity of a list of ports** are those of the ports, on both sides. -/
theorem idPorts_words_both : ∀ (ps : List (ℕ × Bool)) {u v : List (Fin P.R.letters)} {e : Expr P.R.signature u v}
    {p : List ℕ}, CExpr.expandVars X (Cat.plusProgram ws) (Cat.idPorts ws ps) = some (⟨u, v, e⟩, p) →
      u = (Cat.pws ws ps).map X.letterOf ∧ v = (Cat.pws ws ps).map X.letterOf
  | [], u, v, e, p, h => by
      simp only [PlusCatalogue.idPorts, CExpr.expandVars, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨hE, -⟩ := h
      obtain ⟨rfl, hE⟩ := Sigma.mk.inj_iff.mp hE
      obtain ⟨rfl, -⟩ := Sigma.mk.inj_iff.mp (eq_of_heq hE)
      simp [word_emptyPort, PlusCatalogue.pws]
  | [q], u, v, e, p, h => by
      simp only [PlusCatalogue.idPorts, CExpr.expandVars, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨hE, -⟩ := h
      obtain ⟨rfl, hE⟩ := Sigma.mk.inj_iff.mp hE
      obtain ⟨rfl, -⟩ := Sigma.mk.inj_iff.mp (eq_of_heq hE)
      simp [PlusCatalogue.pws]
  | q :: q' :: ps, u, v, e, p, h => by
      obtain ⟨u₁, v₁, u₂, v₂, ef, eg, pf, pg, rfl, rfl, hef, heg, -, -⟩ := cexpand_tensor_inv h
      simp only [CExpr.expandVars, Option.some.injEq, Prod.mk.injEq] at hef
      obtain ⟨hE, -⟩ := hef
      obtain ⟨rfl, hE⟩ := Sigma.mk.inj_iff.mp hE
      obtain ⟨rfl, -⟩ := Sigma.mk.inj_iff.mp (eq_of_heq hE)
      obtain ⟨h1, h2⟩ := idPorts_words_both (q' :: ps) heg
      rw [h1, h2]
      simp [PlusCatalogue.pws]

theorem wordsX_idL {w : Word} (h : Cat.Listed w) : WordsX Cat ws X (idL Cat ws w) (w.map X.letterOf) (w.map X.letterOf) := by
  intro u v e ps he
  have hu := idPorts_words_both Cat ws _ he
  rw [pws_leafPorts w h] at hu
  exact hu

theorem PiecesTyped.comp_left {f g : Term Letter (Section14Composite.Piece P)}
    (h : PiecesTyped Cat ws X (.comp f g)) : PiecesTyped Cat ws X f :=
  ⟨fun a ha => h.1 a (by simp [Term.parts, ha]), fun w hw => h.2 w (by simp [Term.idents, hw])⟩

theorem PiecesTyped.comp_right {f g : Term Letter (Section14Composite.Piece P)}
    (h : PiecesTyped Cat ws X (.comp f g)) : PiecesTyped Cat ws X g :=
  ⟨fun a ha => h.1 a (by simp [Term.parts, ha]), fun w hw => h.2 w (by simp [Term.idents, hw])⟩

theorem PiecesTyped.tensor_left {f g : Term Letter (Section14Composite.Piece P)}
    (h : PiecesTyped Cat ws X (.tensor f g)) : PiecesTyped Cat ws X f :=
  ⟨fun a ha => h.1 a (by simp [Term.parts, ha]), fun w hw => h.2 w (by simp [Term.idents, hw])⟩

theorem PiecesTyped.tensor_right {f g : Term Letter (Section14Composite.Piece P)}
    (h : PiecesTyped Cat ws X (.tensor f g)) : PiecesTyped Cat ws X g :=
  ⟨fun a ha => h.1 a (by simp [Term.parts, ha]), fun w hw => h.2 w (by simp [Term.idents, hw])⟩

/-- **A composite of typed parts expands between its strings**, read as letters of the datum. -/
theorem wordsX_flatten : ∀ (t : Term Letter (Section14Composite.Piece P)), PiecesTyped Cat ws X t →
    WordsX Cat ws X (flatten Cat ws t) ((t.src (plusKinds Cat ws)).map X.letterOf)
      ((t.tgt (plusKinds Cat ws)).map X.letterOf)
  | .atom a, h => fun u v e ps he => (h.1 a (by simp [Term.parts])).2.2 u v e ps he
  | .ident w, h => wordsX_idL Cat ws (h.2 w (by simp [Term.idents]))
  | .comp f g, h => fun u v e ps he => by
      obtain ⟨u₁, v₁, w₁, ef, eg, pf, pg, hf, hg, hE, -⟩ := expandVars_comp_inv he
      obtain ⟨rfl, -⟩ := Sigma.mk.inj_iff.mp hE
      obtain ⟨rfl, -⟩ := Sigma.mk.inj_iff.mp (eq_of_heq (Sigma.mk.inj_iff.mp hE).2)
      exact ⟨(wordsX_flatten f h.comp_left _ _ ef pf hf).1, (wordsX_flatten g h.comp_right _ _ eg pg hg).2⟩
  | .tensor f g, h => fun u v e ps he => by
      obtain ⟨u₁, v₁, u₂, v₂, ef, eg, pf, pg, hf, hg, hE, -⟩ := expandVars_tensor_inv he
      obtain ⟨rfl, -⟩ := Sigma.mk.inj_iff.mp hE
      obtain ⟨rfl, -⟩ := Sigma.mk.inj_iff.mp (eq_of_heq (Sigma.mk.inj_iff.mp hE).2)
      obtain ⟨h1, h2⟩ := wordsX_flatten f h.tensor_left _ _ ef pf hf
      obtain ⟨h3, h4⟩ := wordsX_flatten g h.tensor_right _ _ eg pg hg
      refine ⟨?_, ?_⟩
      · simp [Term.src, h1, h3]
      · simp [Term.tgt, h2, h4]

/-- **The words of a coding** are the words of the expansion. -/
theorem CodesA.wordsX {c : CExpr P.R.signature} {α : PlusVarKey → Option (Fin d)} {ks : List PlusVarKey}
    {u v u₀ v₀ : List (Fin P.R.letters)} {x : CodedE Dt u v}
    (h : CodesA (Dt := Dt) (X := X) (ws := Cat.plusProgram ws) c α ks x) (hw : WordsX Cat ws X c u₀ v₀) :
    u = u₀ ∧ v = v₀ := by
  obtain ⟨_, _, z, ⟨ps, he, -, -⟩, hzu, hzv, -⟩ := h
  obtain ⟨h1, h2⟩ := hw _ _ _ _ he
  exact ⟨hzu.symm.trans h1, hzv.symm.trans h2⟩

/-- **The identity of the leaves of a listed string codes the identity of its letters.** -/
theorem codesA_idL (α : PlusVarKey → Option (Fin d)) {w : Word} (h : Cat.Listed w) :
    CodesA (Dt := Dt) (X := X) (ws := Cat.plusProgram ws) (idL Cat ws w) α [] (CodedE.idW (w.map X.letterOf)) :=
  (codesA_idPorts Cat ws α _).alike (CodedE.alike_idW_congr (portLettersX_leaf_listed Cat ws h))

theorem CodesA.idL_alike {α : PlusVarKey → Option (Fin d)} {w : Word} (hw : Cat.Listed w)
    {u v : List (Fin P.R.letters)} {x : CodedE Dt u v}
    (h : CodesA (Dt := Dt) (X := X) (ws := Cat.plusProgram ws) (idL Cat ws w) α [] x) :
    x.Alike (CodedE.idW (w.map X.letterOf)) :=
  h.alike_of (codesA_idL Cat ws α hw)

/-! ## Parts acting trivially on the register -/

section Reg

variable {n : ℕ} {S : CouponSignature n} {Dt : PTData S d}

/-- **A part without variables acting trivially on the register at a lift**: its summed term at the unit is the
identity of the register beside its value. -/
def RegTrivialX (Dt : PTData S d) (ρ : Dt.H) {u v : List (Fin n)} (e : Expr S u v) : Prop :=
  Dt.den ρ e (fun _ => none) = (1 : Matrix Dt.R.Reg Dt.R.Reg Dt.L.K) ⊗ₖ Expr.value Dt.dim Dt.mat e

theorem regTrivialX_of_value_one (ρ : Dt.H) {w : List (Fin n)} {e : Expr S w w}
    (he : Expr.value Dt.dim Dt.mat e = 1) : RegTrivialX Dt ρ e := by
  unfold RegTrivialX
  rw [show (fun _ => none : ℕ → Option (Fin d)) = noCodes from rfl, Dt.den_free_one ρ he, he,
    Matrix.one_kronecker_one]

theorem regTrivialX_comp (ρ : Dt.H) {u v w : List (Fin n)} {f : Expr S u v} {g : Expr S v w}
    (hf : RegTrivialX Dt ρ f) (hg : RegTrivialX Dt ρ g) : RegTrivialX Dt ρ (Expr.comp f g) := by
  unfold RegTrivialX at *
  have h := CodedE.den_comp (CodedE.free (Dt := Dt) f) (CodedE.free g) ρ
  rw [CodedE.comp_free] at h
  change Dt.den ρ (Expr.comp f g) noCodes = Dt.den ρ g noCodes * Dt.den ρ f noCodes at h
  change Dt.den ρ (Expr.comp f g) noCodes = _
  rw [h]
  change Dt.den ρ g (fun _ => none) * Dt.den ρ f (fun _ => none) = _
  rw [hf, hg, ← Matrix.mul_kronecker_mul, Matrix.one_mul]
  rfl

theorem regTrivialX_tensor (ρ : Dt.H) {u v u' v' : List (Fin n)} {f : Expr S u v} {g : Expr S u' v'}
    (hf : RegTrivialX Dt (@leftLift n Dt.H Dt.grp Dt.σ v' ρ) f) (hg : RegTrivialX Dt ρ g)
    (hperm : @wordPerm n Dt.H Dt.grp Dt.σ u' = @wordPerm n Dt.H Dt.grp Dt.σ v') :
    RegTrivialX Dt ρ (Expr.tensor f g) := by
  letI := Dt.grp
  unfold RegTrivialX at *
  have h := CodedE.den_tensor (CodedE.free (Dt := Dt) f) (CodedE.free g) ρ
  rw [CodedE.tensor_free] at h
  change Dt.den ρ (Expr.tensor f g) noCodes = _ at h
  change Dt.den ρ (Expr.tensor f g) noCodes = _
  rw [h]
  change (denTensor _ _ (Dt.den (leftLift Dt.σ v' ρ) f (fun _ => none)) (Dt.den ρ g (fun _ => none))).submatrix _ _ = _
  rw [hf, hg]
  have hl : leftLift Dt.σ u' ρ = leftLift Dt.σ v' ρ := by simp only [leftLift, hperm]
  rw [hl, denTensor_one_kron]
  ext ⟨p, a⟩ ⟨q, b⟩
  simp [Expr.value, Matrix.kroneckerMap_apply]

end Reg

/-! ## The cups -/

/-- **The facts of the cups of the expansion**: they act trivially on the register at every lift and keep the
permutation of their words. -/
def CupFacts (Dt : PTData P.R.signature d) (X : CompressedExpansion P.R.signature) (pw : WordProgram) : Prop :=
  ∀ (q : ℕ × Bool) (u v : List (Fin P.R.letters)) (e : Expr P.R.signature u v) (ps : List ℕ),
    CExpr.expandVars X pw (.cup q) = some (⟨u, v, e⟩, ps) →
      (∀ ρ, RegTrivialX Dt ρ e) ∧ @wordPerm _ Dt.H Dt.grp Dt.σ u = @wordPerm _ Dt.H Dt.grp Dt.σ v

/-- The cup of a string of the datum, on the leaves of its letters. -/
abbrev cupC (Xw : Word) : CExpr P.R.signature := Cat.cupPorts ws (Section14Composite.leafPorts Cat ws Xw)

theorem regTrivialX_of_valueOne {pw : WordProgram} {c : CExpr P.R.signature} (hc : ValueOne Dt X pw c)
    {u v : List (Fin P.R.letters)} {e : Expr P.R.signature u v} {ps : List ℕ}
    (he : CExpr.expandVars X pw c = some (⟨u, v, e⟩, ps)) :
    (∀ ρ, RegTrivialX Dt ρ e) ∧ @wordPerm _ Dt.H Dt.grp Dt.σ u = @wordPerm _ Dt.H Dt.grp Dt.σ v := by
  obtain ⟨huv, h1⟩ := hc.2 _ _ e ps he
  subst huv
  exact ⟨fun ρ => regTrivialX_of_value_one ρ (eq_of_heq h1), rfl⟩

/-- **The cups of strings act trivially on the register and keep the permutation of their words.** -/
theorem cupPorts_facts (hC : CupFacts Dt X (Cat.plusProgram ws)) :
    ∀ (ps : List (ℕ × Bool)) {u v : List (Fin P.R.letters)} {e : Expr P.R.signature u v} {p : List ℕ},
      CExpr.expandVars X (Cat.plusProgram ws) (Cat.cupPorts ws ps) = some (⟨u, v, e⟩, p) →
        (∀ ρ, RegTrivialX Dt ρ e) ∧ @wordPerm _ Dt.H Dt.grp Dt.σ u = @wordPerm _ Dt.H Dt.grp Dt.σ v
  | [], u, v, e, p, h => regTrivialX_of_valueOne (valueOne_identity Dt X _ _) h
  | [q], u, v, e, p, h => hC q u v e p h
  | q :: q' :: ps, u, v, e, p, h => by
      letI := Dt.grp
      obtain ⟨u₀, v₀, w₀, ec, et, pc, pt, hc, ht, hE, -⟩ := expandVars_comp_inv h
      obtain ⟨rfl, hE'⟩ := Sigma.mk.inj_iff.mp hE
      obtain ⟨rfl, hE''⟩ := Sigma.mk.inj_iff.mp (eq_of_heq hE')
      obtain rfl := eq_of_heq hE''
      obtain ⟨u₁, v₁, u₂, v₂, e₁, e₂, p₁, p₂, rfl, rfl, h₁, h₂, hE₁, -⟩ := cexpand_tensor_inv ht
      obtain rfl := eq_of_heq hE₁
      obtain ⟨u₃, v₃, u₄, v₄, e₃, e₄, p₃, p₄, rfl, rfl, h₃, h₄, hE₃, -⟩ := cexpand_tensor_inv h₂
      obtain rfl := eq_of_heq hE₃
      obtain ⟨r₁, q₁⟩ := regTrivialX_of_valueOne (Dt := Dt) (valueOne_identity Dt X _ _) h₁
      obtain ⟨r₃, q₃⟩ := cupPorts_facts hC (q' :: ps) h₃
      obtain ⟨r₄, q₄⟩ := regTrivialX_of_valueOne (Dt := Dt) (valueOne_identity Dt X _ _) h₄
      obtain ⟨rc, qc⟩ := hC q _ _ ec pc hc
      have p34 : wordPerm Dt.σ (u₃ ++ u₄) = wordPerm Dt.σ (v₃ ++ v₄) := by
        rw [wordPerm_append, wordPerm_append, q₃, q₄]
      refine ⟨fun ρ => regTrivialX_comp ρ (rc ρ) (regTrivialX_tensor ρ (r₁ _)
        (regTrivialX_tensor ρ (r₃ _) (r₄ ρ) q₄) p34), ?_⟩
      rw [qc, wordPerm_append Dt.σ u₁, wordPerm_append Dt.σ v₁, p34, q₁]

theorem cup_words (q : ℕ × Bool) {u v : List (Fin P.R.letters)} {e : Expr P.R.signature u v} {p : List ℕ}
    (h : CExpr.expandVars X (Cat.plusProgram ws) (.cup q) = some (⟨u, v, e⟩, p)) :
    u = [] ∧ v = (Cat.pws ws [q] ++ WordNode.dualWord (Cat.pws ws [q])).map X.letterOf := by
  simp only [CExpr.expandVars, Option.map_eq_some_iff, Prod.mk.injEq] at h
  obtain ⟨e', -, hE, -⟩ := h
  obtain ⟨rfl, hE⟩ := Sigma.mk.inj_iff.mp hE.symm
  obtain ⟨rfl, -⟩ := Sigma.mk.inj_iff.mp (eq_of_heq hE)
  simp [PlusCatalogue.pws]

/-- **The words of the cup of a list of ports**: from the empty word to the string of the ports and its dual. -/
theorem cupPorts_words : ∀ (ps : List (ℕ × Bool)) {u v : List (Fin P.R.letters)} {e : Expr P.R.signature u v}
    {p : List ℕ}, CExpr.expandVars X (Cat.plusProgram ws) (Cat.cupPorts ws ps) = some (⟨u, v, e⟩, p) →
      u = [] ∧ v = (Cat.pws ws ps ++ WordNode.dualWord (Cat.pws ws ps)).map X.letterOf
  | [], u, v, e, p, h => by
      simp only [PlusCatalogue.cupPorts, CExpr.expandVars, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨hE, -⟩ := h
      obtain ⟨rfl, hE⟩ := Sigma.mk.inj_iff.mp hE
      obtain ⟨rfl, -⟩ := Sigma.mk.inj_iff.mp (eq_of_heq hE)
      simp [word_emptyPort, PlusCatalogue.pws, WordNode.dualWord]
  | [q], u, v, e, p, h => cup_words Cat ws q h
  | q :: q' :: ps, u, v, e, p, h => by
      obtain ⟨u₀, v₀, w₀, ec, et, pc, pt, hc, ht, hE, -⟩ := expandVars_comp_inv h
      obtain ⟨rfl, hE'⟩ := Sigma.mk.inj_iff.mp hE
      obtain ⟨rfl, -⟩ := Sigma.mk.inj_iff.mp (eq_of_heq hE')
      obtain ⟨u₁, v₁, u₂, v₂, e₁, e₂, p₁, p₂, -, rfl, h₁, h₂, -, -⟩ := cexpand_tensor_inv ht
      obtain ⟨u₃, v₃, u₄, v₄, e₃, e₄, p₃, p₄, -, rfl, h₃, h₄, -, -⟩ := cexpand_tensor_inv h₂
      obtain ⟨hu0, -⟩ := cup_words Cat ws q hc
      have hv1 := (idPorts_words_both Cat ws [q] h₁).2
      have hv3 := (cupPorts_words (q' :: ps) h₃).2
      have hv4 := (idPorts_words_both Cat ws [(q.1, !q.2)] h₄).2
      refine ⟨hu0, ?_⟩
      rw [hv1, hv3, hv4]
      have hd : Cat.pws ws [(q.1, !q.2)] = WordNode.dualWord (Cat.pws ws [q]) := by
        rcases q with ⟨q₁, b⟩
        cases b <;> simp [PlusCatalogue.pws, portWordAt, dualWord_dualWord'']
      rw [hd]
      simp [PlusCatalogue.pws, dualWord_append', List.map_append]

/-! ## Rearranging identities -/

section Units

variable {n : ℕ} {S : CouponSignature n} {Dt : PTData S d}

theorem CodedE.alike_tensor_idW_empty {u v : List (Fin n)} (x : CodedE Dt u v) : (x.tensor (CodedE.idW [])).Alike x := by
  refine ⟨List.append_nil u, List.append_nil v, fun ρ => ?_⟩
  letI := Dt.grp
  have h := (denS_eq_parts Dt (denS_tensor_nil_right Dt ρ x.e (Expr.id (S := S) []) rfl
    (x.c (leftLift Dt.σ [] ρ)))).2.2
  simp only [leftLift_nil, cutCodes_of_ge (x.cut ρ)] at h
  simp only [CodedE.den, CodedE.tensor, CodedE.idW, CodedE.free, leftLift_nil]
  exact h

theorem CodedE.alike_idW_empty_tensor {u v : List (Fin n)} (x : CodedE Dt u v) : ((CodedE.idW []).tensor x).Alike x := by
  refine CodedE.alike_of_den fun ρ => ?_
  simp only [CodedE.den, CodedE.tensor, CodedE.idW, CodedE.free]
  exact den_tensor_nil_left Dt ρ (Expr.id []) _ rfl _

/-- The identities after a part, split. -/
theorem CodedE.alike_wh_split_right {u v : List (Fin n)} (y : CodedE Dt u v) (a b g : List (Fin n)) :
    ((CodedE.idW a).tensor (y.tensor (CodedE.idW (b ++ g)))).Alike
      (((CodedE.idW a).tensor (y.tensor (CodedE.idW b))).tensor (CodedE.idW g)) := by
  refine ((CodedE.Alike.refl _).tensor ((CodedE.Alike.refl y).tensor (CodedE.alike_idW_tensor b g).symm)).trans ?_
  refine ((CodedE.Alike.refl _).tensor (CodedE.alike_tensor_assoc y _ _).symm).trans ?_
  exact (CodedE.alike_tensor_assoc _ _ _).symm

/-- The identities before a part, split. -/
theorem CodedE.alike_wh_split_left {u v : List (Fin n)} (y : CodedE Dt u v) (f a b : List (Fin n)) :
    ((CodedE.idW (f ++ a)).tensor (y.tensor (CodedE.idW b))).Alike
      ((CodedE.idW f).tensor ((CodedE.idW a).tensor (y.tensor (CodedE.idW b)))) :=
  ((CodedE.alike_idW_tensor f a).symm.tensor (CodedE.Alike.refl _)).trans (CodedE.alike_tensor_assoc _ _ _)

/-- **Two parts on disjoint wires, the first without variables, pass each other.** -/
theorem CodedE.alike_free_swap {P P' Q Q' : List (Fin n)} (ef : Expr S P P') (g : CodedE Dt Q Q')
    (a m r : List (Fin n)) :
    (((CodedE.idW a).tensor ((CodedE.free ef).tensor (CodedE.idW (m ++ (Q ++ r))))).comp
      ((CodedE.idW a).tensor ((CodedE.idW P').tensor ((CodedE.idW m).tensor (g.tensor (CodedE.idW r)))))).Alike
    (((CodedE.idW a).tensor ((CodedE.idW P).tensor ((CodedE.idW m).tensor (g.tensor (CodedE.idW r))))).comp
      ((CodedE.idW a).tensor ((CodedE.free ef).tensor (CodedE.idW (m ++ (Q' ++ r)))))) := by
  refine (CodedE.alike_tensor_id_comp _ _).symm.trans ((CodedE.Alike.refl _).tensor ?_ |>.trans
    (CodedE.alike_tensor_id_comp _ _))
  exact (CodedE.alike_free_left ef _).symm.trans (CodedE.alike_whisker _ _)

end Units

/-! ## Codings of cups -/

/-- The keys of a cup placed in a front. -/
abbrev cupKeys : List PlusVarKey := [] ++ ([] ++ [])

/-- **The cup of a string placed at the position `n` of a front `F`**, written out (the term `frontCup`). -/
abbrev cupAtC (F : Word) (m : ℕ) (Xw : Word) : CExpr P.R.signature :=
  .tensor (idL Cat ws (F.take m)) (.tensor (cupC Cat ws Xw) (idL Cat ws (F.drop m)))

theorem flatten_frontCup (F : Word) (m : ℕ) (Xw : Word) :
    flatten Cat ws (frontCup (plusKinds Cat ws) m F Xw) = cupAtC Cat ws F m Xw := rfl

theorem plusVarCount_cupAtC (F : Word) (m : ℕ) (Xw : Word) : plusVarCount (cupAtC Cat ws F m Xw) = 0 := by
  simp [plusVarCount, plusVarCount_idL, plusVarCount_cupPorts]

theorem CodesA.cup_in {ps : List (ℕ × Bool)} {α : PlusVarKey → Option (Fin d)} {ks : List PlusVarKey}
    {u v : List (Fin P.R.letters)} {x : CodedE Dt u v}
    (h : CodesA (Dt := Dt) (X := X) (ws := Cat.plusProgram ws) (Cat.cupPorts ws ps) α ks x) : u = [] := by
  obtain ⟨_, _, z, ⟨q, he, -, -⟩, hzu, -, -⟩ := h
  exact hzu.symm.trans (cupPorts_words Cat ws ps he).1

theorem CodesA.out_of {c : CExpr P.R.signature} {α : PlusVarKey → Option (Fin d)} {ks : List PlusVarKey}
    {u v v₀ : List (Fin P.R.letters)} {x : CodedE Dt u v}
    (h : CodesA (Dt := Dt) (X := X) (ws := Cat.plusProgram ws) c α ks x)
    (hw : ∀ (u' v' : List (Fin P.R.letters)) (e : Expr P.R.signature u' v') (ps : List ℕ),
      CExpr.expandVars X (Cat.plusProgram ws) c = some (⟨u', v', e⟩, ps) → v' = v₀) : v = v₀ := by
  obtain ⟨_, _, z, ⟨q, he, -, -⟩, -, hzv, -⟩ := h
  exact hzv.symm.trans (hw _ _ _ _ he)

/-- **A cup at the start of a front**: the cup beside the disc and the identity of the empty word codes into the disc
followed by the cup at the position `0`. -/
theorem codesTo_cupStart {D : CExpr P.R.signature} {k : List PlusVarKey} (Xw F : Word) (hF : Cat.Listed F)
    (hD : ∀ (u v : List (Fin P.R.letters)) (e : Expr P.R.signature u v) (ps : List ℕ),
      CExpr.expandVars X (Cat.plusProgram ws) D = some (⟨u, v, e⟩, ps) → v = F.map X.letterOf)
    (cD : plusVarCount D = k.length) :
    CodesTo Dt X (Cat.plusProgram ws) (.tensor (cupC Cat ws Xw) (.tensor D (idL Cat ws []))) ([] ++ (k ++ []))
      (.comp D (cupAtC Cat ws F 0 Xw)) (k ++ cupKeys) := by
  intro α u v x h
  obtain ⟨_, _, _, _, cu, z, hcu, hz, a1⟩ := h.tensor_split (plusVarCount_cupPorts Cat ws _)
  obtain ⟨_, _, _, _, dd, i0, hdd, hi0, a2⟩ := hz.tensor_split cD
  obtain rfl := hcu.cup_in Cat ws
  obtain rfl := hdd.out_of Cat ws hD
  have e0 := hi0.idL_alike Cat ws (w := []) (fun _ h => by simp at h)
  refine (CodesA.comp hdd (CodesA.tensor (codesA_idL Cat ws α (w := F.take 0) (fun _ h => by simp at h))
    (CodesA.tensor hcu (codesA_idL Cat ws α (w := F.drop 0) (by simpa using hF))))).alike ?_
  refine CodedE.Alike.trans ?_ (((CodedE.Alike.refl cu).tensor a2).trans a1)
  refine CodedE.Alike.trans ?_ ((CodedE.Alike.refl cu).tensor
    (((CodedE.Alike.refl dd).tensor e0).trans (CodedE.alike_tensor_idW_empty dd))).symm
  refine CodedE.Alike.trans ?_ (CodedE.alike_whisker cu dd).symm
  refine CodedE.Alike.trans ?_ ((CodedE.alike_idW_empty_tensor dd).symm.comp (CodedE.Alike.refl _))
  exact (CodedE.Alike.refl dd).comp (CodedE.alike_idW_empty_tensor _)

/-- **The expansion of the cup of a string of leaves, without variables, acts trivially on the register.** -/
theorem CodesA.cup_free (hC : CupFacts Dt X (Cat.plusProgram ws)) {Xw : Word} {α : PlusVarKey → Option (Fin d)}
    {u v : List (Fin P.R.letters)} {x : CodedE Dt u v}
    (h : CodesA (Dt := Dt) (X := X) (ws := Cat.plusProgram ws) (cupC Cat ws Xw) α [] x) :
    ∃ (u₁ v₁ : List (Fin P.R.letters)) (e : Expr P.R.signature u₁ v₁), (CodedE.free (Dt := Dt) e).Alike x ∧
      (∀ ρ, RegTrivialX Dt ρ e) ∧ @wordPerm _ Dt.H Dt.grp Dt.σ u₁ = @wordPerm _ Dt.H Dt.grp Dt.σ v₁ := by
  obtain ⟨u₁, v₁, e, he, ha⟩ := h.free_split
  exact ⟨u₁, v₁, e, ha, cupPorts_facts Cat ws hC _ he⟩

/-- **A cup at the end of a front**: the disc beside the cup and the identity of the empty word codes into the disc
followed by the cup at the end, the cups acting trivially on the register. -/
theorem codesTo_cupEnd (hC : CupFacts Dt X (Cat.plusProgram ws)) {D : CExpr P.R.signature} {k : List PlusVarKey}
    (Xw F : Word) (m : ℕ) (hm : F.length ≤ m) (hF : Cat.Listed F)
    (hD : ∀ (u v : List (Fin P.R.letters)) (e : Expr P.R.signature u v) (ps : List ℕ),
      CExpr.expandVars X (Cat.plusProgram ws) D = some (⟨u, v, e⟩, ps) → v = F.map X.letterOf)
    (cD : plusVarCount D = k.length) :
    CodesTo Dt X (Cat.plusProgram ws) (.tensor D (.tensor (cupC Cat ws Xw) (idL Cat ws []))) (k ++ ([] ++ []))
      (.comp D (cupAtC Cat ws F m Xw)) (k ++ cupKeys) := by
  intro α u v x h
  letI := Dt.grp
  obtain ⟨_, _, _, _, dd, z, hdd, hz, a1⟩ := h.tensor_split cD
  obtain ⟨_, _, _, _, cu, i0, hcu, hi0, a2⟩ := z |> fun _ => hz.tensor_split (plusVarCount_cupPorts Cat ws _)
  obtain rfl := hdd.out_of Cat ws hD
  obtain ⟨u₁, v₁, ec, hfe, hreg, hperm⟩ := hcu.cup_free Cat ws hC
  obtain ⟨hu₁, -, -⟩ := id hfe
  obtain rfl := hcu.cup_in Cat ws
  subst hu₁
  have e0 := hi0.idL_alike Cat ws (w := []) (fun _ h => by simp at h)
  have ht : F.take m = F := List.take_of_length_le hm
  have hd : F.drop m = [] := List.drop_of_length_le hm
  have hw : (F.take m).map X.letterOf ++ ([] ++ (F.drop m).map X.letterOf) = F.map X.letterOf := by simp [ht, hd]
  refine (CodesA.comp' hdd (CodesA.tensor (codesA_idL Cat ws α (w := F.take m) (by rw [ht]; exact hF))
    (CodesA.tensor hcu (codesA_idL Cat ws α (w := F.drop m) (by rw [hd]; exact fun _ h => by simp at h))))
    hw).alike ?_
  have hTZ : ((CodedE.idW ((F.take m).map X.letterOf)).tensor (cu.tensor (CodedE.idW ((F.drop m).map X.letterOf)))).Alike
      ((CodedE.idW (F.map X.letterOf)).tensor (CodedE.free (Dt := Dt) ec)) := by
    refine ((CodedE.alike_idW_congr (by rw [ht])).tensor (((CodedE.Alike.refl cu).tensor
      (CodedE.alike_idW_congr (by rw [hd]; rfl))).trans (CodedE.alike_tensor_idW_empty cu))).trans ?_
    exact (CodedE.Alike.refl _).tensor hfe.symm
  have s1 := (CodedE.alike_tensor_idW_empty dd).symm.comp ((CodedE.alike_cast hw rfl _).trans hTZ)
  have s2 := (CodedE.alike_regTrivial_right dd ec hperm hreg).symm
  have s3 : (dd.tensor (CodedE.free (Dt := Dt) ec)).Alike x :=
    ((CodedE.Alike.refl dd).tensor (hfe.trans (((CodedE.Alike.refl cu).tensor e0).trans
      (CodedE.alike_tensor_idW_empty cu)).symm)).trans (((CodedE.Alike.refl dd).tensor a2).trans a1)
  exact s1.trans (s2.trans s3)


/-- **A cup placed in a front acts trivially on the register and keeps the permutation of its words.** -/
theorem cupAtC_facts (hC : CupFacts Dt X (Cat.plusProgram ws)) (F : Word) (m : ℕ) (Xw : Word)
    {u v : List (Fin P.R.letters)} {e : Expr P.R.signature u v} {p : List ℕ}
    (h : CExpr.expandVars X (Cat.plusProgram ws) (cupAtC Cat ws F m Xw) = some (⟨u, v, e⟩, p)) :
    (∀ ρ, RegTrivialX Dt ρ e) ∧ @wordPerm _ Dt.H Dt.grp Dt.σ u = @wordPerm _ Dt.H Dt.grp Dt.σ v := by
  letI := Dt.grp
  obtain ⟨u₁, v₁, u₂, v₂, e₁, e₂, p₁, p₂, rfl, rfl, h₁, h₂, hE₁, -⟩ := cexpand_tensor_inv h
  obtain rfl := eq_of_heq hE₁
  obtain ⟨u₃, v₃, u₄, v₄, e₃, e₄, p₃, p₄, rfl, rfl, h₃, h₄, hE₃, -⟩ := cexpand_tensor_inv h₂
  obtain rfl := eq_of_heq hE₃
  obtain ⟨r₁, q₁⟩ := regTrivialX_of_valueOne (Dt := Dt) (valueOne_idPorts Cat ws Dt X _ _) h₁
  obtain ⟨r₃, q₃⟩ := cupPorts_facts Cat ws hC _ h₃
  obtain ⟨r₄, q₄⟩ := regTrivialX_of_valueOne (Dt := Dt) (valueOne_idPorts Cat ws Dt X _ _) h₄
  have p34 : wordPerm Dt.σ (u₃ ++ u₄) = wordPerm Dt.σ (v₃ ++ v₄) := by
    rw [wordPerm_append, wordPerm_append, q₃, q₄]
  refine ⟨fun ρ => regTrivialX_tensor ρ (r₁ _) (regTrivialX_tensor ρ (r₃ _) (r₄ ρ) q₄) p34, ?_⟩
  rw [wordPerm_append Dt.σ u₁, wordPerm_append Dt.σ v₁, p34, q₁]

/-- **The codings of a cup placed in a front**: the identities beside a coding of the cup. -/
theorem CodesA.cupAtC_inv {F : Word} {m : ℕ} {Xw : Word} (hF : Cat.Listed F) {α : PlusVarKey → Option (Fin d)}
    {u v : List (Fin P.R.letters)} {x : CodedE Dt u v}
    (h : CodesA (Dt := Dt) (X := X) (ws := Cat.plusProgram ws) (cupAtC Cat ws F m Xw) α cupKeys x) :
    ∃ (v₁ : List (Fin P.R.letters)) (cu : CodedE Dt [] v₁),
      CodesA (Dt := Dt) (X := X) (ws := Cat.plusProgram ws) (cupC Cat ws Xw) α [] cu ∧
        ((CodedE.idW ((F.take m).map X.letterOf)).tensor (cu.tensor (CodedE.idW ((F.drop m).map X.letterOf)))).Alike x := by
  obtain ⟨_, _, _, _, iA, z, hiA, hz, a3⟩ := h.tensor_split (plusVarCount_idL Cat ws _)
  obtain ⟨_, _, _, _, cu, iB, hcu, hiB, a4⟩ := hz.tensor_split (plusVarCount_cupPorts Cat ws _)
  obtain rfl := hcu.cup_in Cat ws
  refine ⟨_, cu, hcu, ?_⟩
  exact ((hiA.idL_alike Cat ws (fun a ha => hF a (List.mem_of_mem_take ha))).symm.tensor
    ((CodedE.Alike.refl cu).tensor (hiB.idL_alike Cat ws
      (fun a ha => hF a (List.mem_of_mem_drop ha))).symm)).trans
    (((CodedE.Alike.refl iA).tensor a4).trans a3)

/-- **A cup in the front of the first factor of a juxtaposition** moves after the juxtaposition. -/
theorem codesTo_cupTensorLeft {D R : CExpr P.R.signature} {kd kr : List PlusVarKey} (Xw Fd Fr : Word) (m : ℕ)
    (hm : m ≤ Fd.length) (hFd : Cat.Listed Fd) (hFr : Cat.Listed Fr)
    (hD : ∀ (u v : List (Fin P.R.letters)) (e : Expr P.R.signature u v) (ps : List ℕ),
      CExpr.expandVars X (Cat.plusProgram ws) D = some (⟨u, v, e⟩, ps) → v = Fd.map X.letterOf)
    (hR : ∀ (u v : List (Fin P.R.letters)) (e : Expr P.R.signature u v) (ps : List ℕ),
      CExpr.expandVars X (Cat.plusProgram ws) R = some (⟨u, v, e⟩, ps) → v = Fr.map X.letterOf)
    (cD : plusVarCount D = kd.length) :
    CodesTo Dt X (Cat.plusProgram ws) (.tensor (.comp D (cupAtC Cat ws Fd m Xw)) R) ((kd ++ cupKeys) ++ kr)
      (.comp (.tensor D R) (cupAtC Cat ws (Fd ++ Fr) m Xw)) ((kd ++ kr) ++ cupKeys) := by
  intro α u v x h
  obtain ⟨_, _, _, _, y, rr, hy, hrr, a1⟩ := h.tensor_split (by simp [plusVarCount, cD, plusVarCount_idL, plusVarCount_cupPorts])
  obtain ⟨_, _, _, dd, c, hdd, hc, a2⟩ := hy.comp_split cD
  obtain rfl := hdd.out_of Cat ws hD
  obtain rfl := hrr.out_of Cat ws hR
  obtain ⟨v₁, cu, hcu, hcA⟩ := hc.cupAtC_inv Cat ws hFd
  have ht : (Fd ++ Fr).take m = Fd.take m := List.take_append_of_le_length hm
  have hd : (Fd ++ Fr).drop m = Fd.drop m ++ Fr := List.drop_append_of_le_length hm
  have hw : ((Fd ++ Fr).take m).map X.letterOf ++ ([] ++ ((Fd ++ Fr).drop m).map X.letterOf) =
      Fd.map X.letterOf ++ Fr.map X.letterOf := by
    rw [ht, hd]; simp only [List.nil_append, List.map_append, ← List.append_assoc, ← List.map_append,
      List.take_append_drop]
  have hLr : Cat.Listed (Fd ++ Fr) := fun a ha => (List.mem_append.mp ha).elim (hFd a) (hFr a)
  refine (CodesA.comp' (CodesA.tensor hdd hrr) (CodesA.tensor (codesA_idL Cat ws α (w := (Fd ++ Fr).take m)
    (fun a ha => hLr a (List.mem_of_mem_take ha)))
    (CodesA.tensor hcu (codesA_idL Cat ws α (w := (Fd ++ Fr).drop m) (fun a ha => hLr a (List.mem_of_mem_drop ha)))))
    hw).alike ?_
  have hT : ((CodedE.idW (((Fd ++ Fr).take m).map X.letterOf)).tensor (cu.tensor
      (CodedE.idW (((Fd ++ Fr).drop m).map X.letterOf)))).Alike (c.tensor (CodedE.idW (Fr.map X.letterOf))) := by
    refine ((CodedE.alike_idW_congr (by rw [ht])).tensor ((CodedE.Alike.refl cu).tensor
      (CodedE.alike_idW_congr (by rw [hd, List.map_append])))).trans ?_
    exact (CodedE.alike_wh_split_right cu _ _ _).trans (hcA.tensor (CodedE.Alike.refl _))
  have s1 := (CodedE.Alike.refl (dd.tensor rr)).comp ((CodedE.alike_cast hw rfl _).trans hT)
  have s2 := (CodedE.alike_whisker dd rr).comp (CodedE.Alike.refl (c.tensor (CodedE.idW (Fr.map X.letterOf))))
  have s3 := CodedE.alike_comp_assoc ((CodedE.idW _).tensor rr) (dd.tensor (CodedE.idW (Fr.map X.letterOf)))
    (c.tensor (CodedE.idW (Fr.map X.letterOf)))
  have s4 := (CodedE.Alike.refl ((CodedE.idW _).tensor rr)).comp (CodedE.alike_tensor_comp_id dd c).symm
  have s5 := (CodedE.alike_whisker (dd.comp c) rr).symm
  exact s1.trans (s2.trans (s3.trans (s4.trans (s5.trans ((a2.tensor (CodedE.Alike.refl rr)).trans a1)))))

/-- **A cup in the front of the second factor of a juxtaposition** moves after the juxtaposition, the cups acting
trivially on the register. -/
theorem codesTo_cupTensorRight (hC : CupFacts Dt X (Cat.plusProgram ws)) {D R : CExpr P.R.signature}
    {kd kr : List PlusVarKey} (Xw Fd Fr : Word) (m : ℕ) (hm : Fd.length ≤ m) (hFd : Cat.Listed Fd)
    (hFr : Cat.Listed Fr)
    (hD : ∀ (u v : List (Fin P.R.letters)) (e : Expr P.R.signature u v) (ps : List ℕ),
      CExpr.expandVars X (Cat.plusProgram ws) D = some (⟨u, v, e⟩, ps) → v = Fd.map X.letterOf)
    (hR : ∀ (u v : List (Fin P.R.letters)) (e : Expr P.R.signature u v) (ps : List ℕ),
      CExpr.expandVars X (Cat.plusProgram ws) R = some (⟨u, v, e⟩, ps) → v = Fr.map X.letterOf)
    (cD : plusVarCount D = kd.length) (cR : plusVarCount R = kr.length) :
    CodesTo Dt X (Cat.plusProgram ws) (.tensor D (.comp R (cupAtC Cat ws Fr (m - Fd.length) Xw))) (kd ++ (kr ++ cupKeys))
      (.comp (.tensor D R) (cupAtC Cat ws (Fd ++ Fr) m Xw)) ((kd ++ kr) ++ cupKeys) := by
  intro α u v x h
  letI := Dt.grp
  obtain ⟨_, _, _, _, dd, y, hdd, hy, a1⟩ := h.tensor_split cD
  obtain ⟨_, _, _, rr, c, hrr, hc, a2⟩ := hy.comp_split cR
  obtain rfl := hdd.out_of Cat ws hD
  obtain rfl := hrr.out_of Cat ws hR
  obtain ⟨v₁, cu, hcu, hcA⟩ := hc.cupAtC_inv Cat ws hFr
  obtain ⟨u₂, v₂, ec, hec, hecA⟩ := CodesA.free_split (Dt := Dt) (X := X) (ws := Cat.plusProgram ws)
    (c := cupAtC Cat ws Fr (m - Fd.length) Xw) hc
  obtain ⟨hu₂, -, -⟩ := id hecA
  subst hu₂
  obtain ⟨hreg, hperm⟩ := cupAtC_facts Cat ws hC Fr (m - Fd.length) Xw hec
  have ht : (Fd ++ Fr).take m = Fd ++ Fr.take (m - Fd.length) := by
    rw [List.take_append, List.take_of_length_le hm]
  have hd : (Fd ++ Fr).drop m = Fr.drop (m - Fd.length) := by
    rw [List.drop_append, List.drop_of_length_le hm, List.nil_append]
  have hw : ((Fd ++ Fr).take m).map X.letterOf ++ ([] ++ ((Fd ++ Fr).drop m).map X.letterOf) =
      Fd.map X.letterOf ++ Fr.map X.letterOf := by
    rw [ht, hd]; simp only [List.nil_append, List.map_append, List.append_assoc, ← List.map_append,
      List.take_append_drop]
  have hLr : Cat.Listed (Fd ++ Fr) := fun a ha => (List.mem_append.mp ha).elim (hFd a) (hFr a)
  refine (CodesA.comp' (CodesA.tensor hdd hrr) (CodesA.tensor (codesA_idL Cat ws α (w := (Fd ++ Fr).take m)
    (fun a ha => hLr a (List.mem_of_mem_take ha)))
    (CodesA.tensor hcu (codesA_idL Cat ws α (w := (Fd ++ Fr).drop m) (fun a ha => hLr a (List.mem_of_mem_drop ha)))))
    hw).alike ?_
  have hT : ((CodedE.idW (((Fd ++ Fr).take m).map X.letterOf)).tensor (cu.tensor
      (CodedE.idW (((Fd ++ Fr).drop m).map X.letterOf)))).Alike
        ((CodedE.idW (Fd.map X.letterOf)).tensor (CodedE.free (Dt := Dt) ec)) := by
    refine ((CodedE.alike_idW_congr (by rw [ht, List.map_append])).tensor ((CodedE.Alike.refl cu).tensor
      (CodedE.alike_idW_congr (by rw [hd])))).trans ?_
    exact (CodedE.alike_wh_split_left cu _ _ _).trans ((CodedE.Alike.refl _).tensor (hcA.trans hecA.symm))
  have s1 := (CodedE.Alike.refl (dd.tensor rr)).comp ((CodedE.alike_cast hw rfl _).trans hT)
  have s2 := (CodedE.alike_whisker dd rr).comp
    (CodedE.Alike.refl ((CodedE.idW (Fd.map X.letterOf)).tensor (CodedE.free (Dt := Dt) ec)))
  have s3 := CodedE.alike_comp_assoc ((CodedE.idW _).tensor rr) (dd.tensor (CodedE.idW (Fr.map X.letterOf)))
    ((CodedE.idW (Fd.map X.letterOf)).tensor (CodedE.free (Dt := Dt) ec))
  have s4 := (CodedE.Alike.refl ((CodedE.idW _).tensor rr)).comp ((CodedE.alike_regTrivial_right dd ec hperm hreg).symm.trans
    (((CodedE.Alike.refl dd).tensor hecA).trans (CodedE.alike_whisker dd c)))
  have s5 := (CodedE.alike_comp_assoc ((CodedE.idW _).tensor rr) ((CodedE.idW _).tensor c)
    (dd.tensor (CodedE.idW _))).symm
  have s6 := (CodedE.alike_tensor_id_comp rr c).symm.comp (CodedE.Alike.refl (dd.tensor (CodedE.idW _)))
  have s7 := (CodedE.alike_whisker dd (rr.comp c)).symm
  exact s1.trans (s2.trans (s3.trans (s4.trans (s5.trans (s6.trans (s7.trans
    (((CodedE.Alike.refl dd).tensor a2).trans a1)))))))

end SymPlGH.Paper.Section14Record
