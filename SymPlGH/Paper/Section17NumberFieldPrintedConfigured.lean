module

public import SymPlGH.Paper.Section17EntriesAvg
public import SymPlGH.Paper.Section17NumberFieldSlotForm
public import SymPlGH.Evaluation.Odd.Record.ComplexEmbeddingAlgebraic

/-!
# Lemma 17.29 (b): the configured arrays of the plain atoms have slot form

The face labels and the tags select the array of an atom before its slot program is applied (the paragraph "Slots,
moves and the slot form" of the proof of Lemma 17.27). So the arrays are a finite family indexed by a coupon of the
signature with its readers, a configuration of three tags and a face label (`cfgMat`): the strand matrix of the atom
at the tags `τ` and the label `l` (`atomMatAtP`), with the references to the three entries of the tuple `τ`
(`cfgRefs`), the reference configuration of which is `τ` (`refConfig_cfgRefs`). Every atom at every tuple of tags and
references is one of them (`atomMovesP_eq_cfg`, `atomMatAtP_eq_cfg`).

At every configuration and label the complex arrays of the family are the kernels of the complex programs of their
moves on the slots of their words, with homogeneous moves of fixed degrees (`cfg_ribbonFormS`, `cfg_homog`), and
their entries are algebraic, being complex images of the exact field (`cfg_algebraic`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Paper.Section17

open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Ordinary.TypedRecord
open SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon SymPlGH.Evaluation.Ordinary.TypedRecord.Strand
open Matrix

/-- **The references to the three entries of a tuple of three tags.** -/
def cfgRefs : TagRefs := ((false, 0), (false, 1), (false, 2))

/-- **The tuple of the three tags of a configuration.** -/
def cfgTuple {d : ℕ} (τ : Config d) : Fin 3 → Fin d := ![τ.1, τ.2.1, τ.2.2]

theorem refConfig_cfgRefs {d : ℕ} [NeZero d] (τ : Config d) :
    refConfig (List.ofFn (cfgTuple τ), List.ofFn (cfgTuple τ)) cfgRefs = τ := by
  obtain ⟨a, b, c⟩ := τ
  simp [refConfig, refTag, cfgRefs, cfgTuple, List.ofFn_succ]

open Classical in
/-- **The degree of a homogeneous move** (zero if it has none). -/
def moveDeg {K : Type} [CommRing K] {d : ℕ} [NeZero d] (par : Fin d → ZMod 2) (m : Move K d) : ZMod 2 :=
  if h : ∃ s, MoveHomog par (m, s) then h.choose else 0

theorem moveHomog_moveDeg {K : Type} [CommRing K] {d : ℕ} [NeZero d] (par : Fin d → ZMod 2) {m : Move K d}
    (h : ∃ s, MoveHomog par (m, s)) : MoveHomog par (m, moveDeg par m) := by
  unfold moveDeg
  rw [dif_pos h]
  exact h.choose_spec

/-- **A homogeneous move stays homogeneous, with its degree, under a ring map.** -/
theorem moveHomog_moveMapEntries {K K' : Type} [CommRing K] [CommRing K'] {d : ℕ} [NeZero d]
    (par : Fin d → ZMod 2) (f : K →+* K') {m : Move K d} {s : ZMod 2} (h : MoveHomog par (m, s)) :
    MoveHomog par (moveMapEntries f m, s) := by
  cases m with
  | cross i => trivial
  | mat i A => exact fun x y hxy => h x y fun h0 => hxy (by simp [moveFixedMat, h0])
  | cup i A => exact fun x y hxy => h x y fun h0 => hxy (by simp [moveFixedMat, h0])
  | cap i A => exact fun x y hxy => h x y fun h0 => hxy (by simp [moveFixedMat, h0])

theorem moveSkel_moveMapEntries {K K' : Type} [Zero K] {d : ℕ} (f : K → K') (m : Move K d) :
    moveSkel (moveMapEntries f m) = moveSkel m := by
  cases m <;> rfl

section Configured

variable {G : Type} [CommGroup G] [DecidableEq G] {N : ℕ} [NeZero N] {W : Type}
  {Lp : PlanarCounting.Statement.ExactFieldPresentation}
  {T : TypedRecordTables Lp} [NeZero T.letters] (ρ : CompiledRoles T N W)
  (roleOf : Fin T.signature.coupons → CompiledRole N W)
  {n : ℕ} {d : ℕ} [NeZero d] (tagTr : Fin d → G)
  {J₀ : Type} [Fintype J₀] [DecidableEq J₀] [MulAction G J₀] (lineR : LineLetter N → Equiv.Perm J₀)
  (trXL : Bool → J₀ → J₀ → G)
  {sd : ℕ} [NeZero sd] (crd : G × Fin n ↪ Fin sd)
  (frL : Slot N T.letters T.signature.coupons → Fin d → Fin d → Fin d → J₀ → Matrix (Fin n) (Fin n) Lp.K)
  (frRL : Slot N T.letters T.signature.coupons → Fin d → G → J₀ → Matrix (Fin n) (Fin n) Lp.K)
  (frSh : Slot N T.letters T.signature.coupons → Config d → J₀ → ZMod 2)
  (plainML : Slot N T.letters T.signature.coupons → J₀ → Matrix (Fin sd) (Fin sd) Lp.K) (σc : Lp.K →+* Lp.K)
  (par : Fin sd → ZMod 2)

/-- **The moves of the configured atom** `c` at the configuration `τ` and the label `l`. -/
def cfgMoves (τ : Config d) (l : J₀) (c : Fin (withReaders T.signature).coupons) : List (Move Lp.K sd) :=
  atomMovesP ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc (cfgTuple τ) l (c, cfgRefs)

/-- **The configured array** of the coupon `c` at the configuration `τ` and the label `l`, over the exact field. -/
def cfgMatK (τ : Config d) (l : J₀) (c : Fin (withReaders T.signature).coupons) :
    Matrix (WordIdx (strandDim (d := sd) (sOf ρ)) ((withReaders T.signature).output c))
      (WordIdx (strandDim (d := sd) (sOf ρ)) ((withReaders T.signature).input c)) Lp.K :=
  atomMatAtP ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par (cfgTuple τ) l (c, cfgRefs)

/-- **The complex configured array.** -/
def cfgMat (τ : Config d) (l : J₀) (c : Fin (withReaders T.signature).coupons) :
    Matrix (WordIdx (strandDim (d := sd) (sOf ρ)) ((withReaders T.signature).output c))
      (WordIdx (strandDim (d := sd) (sOf ρ)) ((withReaders T.signature).input c)) ℂ :=
  (cfgMatK ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par τ l c).map Lp.complexEmbedding

/-- **The complex program of the configured atom**, every move with its degree. -/
def cfgProg (τ : Config d) (l : J₀) (c : Fin (withReaders T.signature).coupons) : List (Move ℂ sd × ZMod 2) :=
  (cfgMoves ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc τ l c).map fun m =>
    (moveMapEntries Lp.complexEmbedding m, moveDeg par m)

/-- **Every atom at a tuple of tags and references is a configured atom**: its moves are those at the configuration
of its references. -/
theorem atomMovesP_eq_cfg {kt : ℕ} (t : Fin kt → Fin d) (l : J₀) (a : RefAtom (withReaders T.signature)) :
    atomMovesP ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc t l a =
      cfgMoves ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc
        (refConfig (List.ofFn t, List.ofFn t) a.2) l a.1 := by
  obtain ⟨c, r⟩ := a
  simp only [cfgMoves, atomMovesP, refConfig_cfgRefs]

theorem atomMatAtP_eq_cfg {kt : ℕ} (t : Fin kt → Fin d) (l : J₀) (a : RefAtom (withReaders T.signature)) :
    atomMatAtP ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par t l a =
      cfgMatK ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par
        (refConfig (List.ofFn t, List.ofFn t) a.2) l a.1 := by
  funext y x
  simp only [cfgMatK, atomMatAtP]
  rw [atomMovesP_eq_cfg]
  rfl

/-- **The entries of the configured arrays are algebraic.** -/
theorem cfg_algebraic (τ : Config d) (l : J₀) (c : Fin (withReaders T.signature).coupons) (y x) :
    IsAlgebraic ℚ (cfgMat ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par τ l c y x) :=
  SymPlGH.Evaluation.Odd.Record.isAlgebraic_complexEmbedding_record Lp _

variable (hcov : ∀ c, ρ.coupon (roleOf c) = c)

include hcov in
/-- **The configured arrays have slot form** (Lemma 17.27, at the cut): at every configuration and label the complex
array of every coupon is the kernel of the complex program of its moves on the slots of its words. -/
theorem cfg_ribbonFormS (τ : Config d) (l : J₀) :
    RibbonFormS par (sOf ρ) (cfgMat ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par τ l)
      fun c => (cfgProg ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par τ l c).map Prod.fst := by
  have hmap : ∀ c, (cfgProg ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par τ l c).map Prod.fst =
      (cfgMoves ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc τ l c).map
        (moveMapEntries Lp.complexEmbedding) := fun c => by
    simp only [cfgProg, List.map_map]
    rfl
  have hskel : ∀ c, ((cfgProg ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par τ l c).map
      Prod.fst).map moveSkel = (cfgMoves ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc τ l c).map
        moveSkel := fun c => by
    rw [hmap, List.map_map]
    exact List.map_congr_left fun m _ => moveSkel_moveMapEntries _ m
  have hr := fun c => atomMovesP_range ρ d roleOf hcov tagTr lineR trXL crd frL frRL frSh plainML σc
    (cfgTuple τ) l (c, cfgRefs)
  refine ⟨fun c => ?_, fun c => ?_, fun c y x => ?_⟩
  · exact (inRange_widthOut_of_skel _ _ (hskel c) _).1.mpr (hr c).1
  · rw [(inRange_widthOut_of_skel _ _ (hskel c) _).2]
    exact (hr c).2
  · rw [hmap, kern_moveMapEntries]
    rfl

variable (parI : Fin n → ZMod 2) (hpar : ∀ g i, par (crd (g, i)) = parI i)
  (hfrL : ∀ sl v v₁ v₂ l, HomogMat parI (frL sl v v₁ v₂ l) (frSh sl (v, v₁, v₂) l))
  (hfrRL : ∀ sl (τ : Config d) h l, HomogMat parI (frRL sl τ.1 h l) (frSh sl τ l))
  (hplainL : ∀ (sl : Slot N T.letters T.signature.coupons) (τ : Config d) l, sl.Plain →
    HomogMat par (plainML sl l) (frSh sl τ l))

include hpar hfrL hfrRL hplainL in
/-- **The moves of the configured programs are homogeneous, with their degrees.** -/
theorem cfg_homog (τ : Config d) (l : J₀) (c : Fin (withReaders T.signature).coupons) :
    ∀ μ ∈ cfgProg ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par τ l c, MoveHomog par μ := by
  intro μ hμ
  simp only [cfgProg, List.mem_map] at hμ
  obtain ⟨m, hm, rfl⟩ := hμ
  exact moveHomog_moveMapEntries par _ (moveHomog_moveDeg par
    (SymPlGH.Paper.Section17Slots.atomMovesP_homog ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par parI
      hpar hfrL hfrRL hplainL (cfgTuple τ) l (c, cfgRefs) m hm))

end Configured

end SymPlGH.Paper.Section17
