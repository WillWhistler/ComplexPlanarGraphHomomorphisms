module

public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutAssemblyQAvg
public import SymPlGH.Evaluation.Ordinary.Record.Strands.LiveFamilyAbsorb
public import SymPlGH.Evaluation.Ordinary.Record.PhysGaugeTags
public import SymPlGH.Evaluation.Ordinary.Record.Cut.Notation

/-!
# The fibre family of the configured data vanishes off the live tuples

See Lemma 17.27.

Let `M` be maps of the letters whose fibres have their nonzero entries on live coordinates (`hPkL`, read through the
Kronecker operators `recProj`). When the components of the controlled projectors of the sort letters commute with the
fibres of `M` (`hQc`, `hGc`), the maps of the coupons at the atoms are absorbed by the word maps of `M` on both sides
(`hgo`) and the components of the readers are absorbed by the fibres of `M` (`hrd`), the fibre family of the configured
data in Kronecker coordinates is absorbed on both sides by the Kronecker products of the operators of `M`, so it
vanishes off the tuples of live letters (`physKFam_eq_zero_of_dead`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Evaluation.Parity SymPlGH.Evaluation.Structural SymPlGH.Decision.Spaces Word
open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Ordinary SymPlGH.Geometry LabelProp Strand CodeLegs
open PlanarCounting.Statement SymPlGH.GHStatement
open SymPlGH.Evaluation.Ordinary.Palette (PLetter RoleParity)
open SymPlGH.OrderedCoordinateMatrix Matrix
open scoped Matrix Kronecker

namespace Ribbon

section Cast

variable {ι : Type} {F : Alphabet (Option ι)} {J₀ : Type} [Fintype J₀] [DecidableEq J₀]
  {line neutral evenSort : Option ι → Prop} {reader : ∀ W : Word (Option ι), Set (Mat F.dim W W)}
  (Φ : LabelledSuperFibre F J₀ line neutral evenSort reader) {n : ℕ} (σ : Fin n → ι)
  (M : ∀ x : Fin n, Mat F.dim (.letter (some (σ x))) (.letter (some (σ x)))) (hM : ∀ x, M x ∈ F.homSpan _ _)

attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

/-- A family absorbed by a word map on the output stays absorbed when carried to equal words. -/
theorem listCast_absorb_out {u v u' v' : List (Fin n)} (hu : u = u') (hv : v = v')
    (A : ∀ b c : J₀, Matrix (Φ.Idx (ofList (someL σ) v) b c) (Φ.Idx (ofList (someL σ) u) b c) ℂ)
    (hA : ∀ b c, Φ.map ⟨wordMapOf (someL σ) M v, wordMapOf_mem F (someL σ) M hM v⟩ b c * A b c = A b c)
    (b c : J₀) :
    Φ.map ⟨wordMapOf (someL σ) M v', wordMapOf_mem F (someL σ) M hM v'⟩ b c *
        listCast (X := fun u v => ∀ b c : J₀,
          Matrix (Φ.Idx (ofList (someL σ) v) b c) (Φ.Idx (ofList (someL σ) u) b c) ℂ) hu hv A b c =
      listCast (X := fun u v => ∀ b c : J₀,
          Matrix (Φ.Idx (ofList (someL σ) v) b c) (Φ.Idx (ofList (someL σ) u) b c) ℂ) hu hv A b c := by
  subst hu hv
  exact hA b c

/-- A family absorbed by a word map on the input stays absorbed when carried to equal words. -/
theorem listCast_absorb_in {u v u' v' : List (Fin n)} (hu : u = u') (hv : v = v')
    (A : ∀ b c : J₀, Matrix (Φ.Idx (ofList (someL σ) v) b c) (Φ.Idx (ofList (someL σ) u) b c) ℂ)
    (hA : ∀ b c, A b c * Φ.map ⟨wordMapOf (someL σ) M u, wordMapOf_mem F (someL σ) M hM u⟩ b c = A b c)
    (b c : J₀) :
    listCast (X := fun u v => ∀ b c : J₀,
          Matrix (Φ.Idx (ofList (someL σ) v) b c) (Φ.Idx (ofList (someL σ) u) b c) ℂ) hu hv A b c *
        Φ.map ⟨wordMapOf (someL σ) M u', wordMapOf_mem F (someL σ) M hM u'⟩ b c =
      listCast (X := fun u v => ∀ b c : J₀,
          Matrix (Φ.Idx (ofList (someL σ) v) b c) (Φ.Idx (ofList (someL σ) u) b c) ℂ) hu hv A b c := by
  subst hu hv
  exact hA b c

/-- **The fibre of the word map of a one-letter word** is the fibre of the map of the letter on the word followed by
the empty word. -/
theorem map_wordMapOf_single (x : Fin n) (b c : J₀) :
    Φ.map ⟨wordMapOf (someL σ) M [x], wordMapOf_mem F (someL σ) M hM [x]⟩ b c =
      listEndFib Φ b c (Φ.map ⟨M x, hM x⟩ b c) := by
  rw [← map_listEnd_fib]
  congr 1
  exact Subtype.ext (listEnd_val (F := F) ⟨M x, hM x⟩).symm

end Cast

variable {q : ℕ} {P : Presentation q}
  {Lf : SymPlGH.Assembly.OrdinaryLift fun x y => P.field.complexEmbedding (Matrix.of P.interaction.table x y)}
  {hdiag : ∀ a, Lf.core a a = 1} {scale : Lf.scale = 1}
  {frt : SymPlGH.FiniteType.OrdinaryFRT (Matrix.of P.interaction.table)}
  {r₀ : ℕ} {hr₀ : Odd r₀} {hrh₀ : r₀ < Lf.period} {hW₀ : ∃ a, liftMoment Lf a r₀ ≠ 0}
  (T : PhysTagsC Lf hdiag scale frt hr₀ hrh₀ hW₀) {extra : Finset ℂ} (R : PhysRecordField P (physCover T extra))

attribute [local instance] physChargeComm physChargeFintype physChargeDecEq physBlockFintype
attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

variable (F : Alphabet (PLetter Lf.period))
  {J₀ : Type} [Fintype J₀] [DecidableEq J₀] {line neutral evenSort : PLetter Lf.period → Prop}
  {reader : ∀ W : Word (PLetter Lf.period), Set (Mat F.dim W W)}
  {Rg : RegularFibre F J₀} (Pp : PlainPalette Rg line neutral evenSort reader) (gg : FibreGauge Rg)
  {Dp : ℕ} (C : CodeFibre (Pp.gauge gg).fibre Dp) (O : CodeOps F) (hO : OpsLiteral C O)
  (RQℓ : ∀ x : Fin (physTables T R).letters, Mat F.dim (.letter (someL (physLetterT T R) x))
    (.tensor codeLetter (.letter (someL (physLetterT T R) x))))
  (hRQℓ : ∀ x, RReal (F := F) (RQℓ x))
  (RGℓ : ∀ x : Fin (physTables T R).letters, Mat F.dim (.letter (someL (physLetterT T R) x))
    (.tensor codeLetter (.letter (someL (physLetterT T R) x))))
  (hRGℓ : ∀ x, RReal (F := F) (RGℓ x))
  (gR : ∀ c : Fin (physTables T R).signature.coupons, RoleParity (physRoleOf T R c) →
    Mat F.dim (ofList (someL (physLetterT T R)) ((physTables T R).signature.input c))
      (ofList (someL (physLetterT T R)) ((physTables T R).signature.output c)))
  (hgR : ∀ c h, RReal (F := F) (gR c h))
  (hzero : ∀ X Y : Word (PLetter Lf.period), RReal (F := F) (0 : Mat F.dim X Y))
  (rdℓ : ∀ x : Fin (physTables T R).letters, Mat F.dim (.letter (someL (physLetterT T R) x))
    (.tensor codeLetter (.letter (someL (physLetterT T R) x))))
  (hrdℓ : ∀ x, RReal (F := F) (rdℓ x)) {D : ℕ} [NeZero D] (e : Fin D ≃ Fin Dp)

open scoped Notation.PΦ SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.PL Notation.PRo Notation.PSig_2

variable (M : ∀ x : Fin (physTables T R).letters, Mat F.dim (.letter (someL (physLetterT T R) x))
    (.letter (someL (physLetterT T R) x))) (hM : ∀ x, M x ∈ F.homSpan _ _)
  (live : ∀ x, Fin (pdim PΦ PL x) → Prop)


/-- **The Kronecker operators of the fibres of maps commuting with the components of a controlled projector commute
with its reader projectors.** -/
theorem recProj_comm_physPj
    (RQ : ∀ x : Fin (physTables T R).letters, Mat F.dim (.letter (PL x)) (.tensor codeLetter (.letter (PL x))))
    (h_rq : ∀ x, RReal (F := F) (RQ x))
    (hc : ∀ x (j : Fin Dp) (b c : J₀), IsSortT PRo x →
      Commute ((PΦ).map ⟨M x, hM x⟩ b c) (codeCompOf C ⟨RQ x, (h_rq x).mem⟩ b c j)) {k : ℕ} (z : Fin k → Fin D)
    (x : Fin (physTables T R).letters) (t' : ℕ) :
    Commute (recProj PΦ (physLetterT T R) (fun x b c => (PΦ).map ⟨M x, hM x⟩ b c) x)
      (physPj T R F PΦ C RQ h_rq e z x t') := by
  by_cases hx : IsSortT PRo x
  · rw [phys_h_pj T R F PΦ C RQ h_rq e z x t' hx]
    unfold Commute SemiconjBy recProj
    rw [readerKron_mul, readerKron_mul]
    congr 1
    funext b c
    rw [physQc_eq, ← listEndFib_mul, ← listEndFib_mul, (hc x _ b c hx).eq]
  · have h1 : physPj T R F PΦ C RQ h_rq e z x t' = 1 := by simp only [physPj, hx, ite_false]
    rw [h1]
    exact Commute.one_right _

set_option maxHeartbeats 560000 in
/-- **The fibre family of the configured data vanishes off the tuples of live letters** (Lemma 17.27): when the fibres
of `M` live on live coordinates (`hPkL`), commute with the components of the controlled projectors of the sort letters
(`hQc`, `hGc`), absorb the maps of the coupons at the atoms (`hgo`, `hgi`) and the components of the readers (`hrd`). -/
theorem physKFam_eq_zero_of_dead
    (hPkL : ∀ x t t', recProj PΦ (physLetterT T R) (fun x b c => (PΦ).map ⟨M x, hM x⟩ b c) x t t' ≠ 0 →
      live x t ∧ live x t')
    (hQc : ∀ x (j : Fin Dp) (b c : J₀), IsSortT PRo x →
      Commute ((PΦ).map ⟨M x, hM x⟩ b c) (codeCompOf C ⟨RQℓ x, (hRQℓ x).mem⟩ b c j))
    (hGc : ∀ x (j : Fin Dp) (b c : J₀), IsSortT PRo x →
      Commute ((PΦ).map ⟨M x, hM x⟩ b c) (codeCompOf C ⟨RGℓ x, (hRGℓ x).mem⟩ b c j))
    (hgo : ∀ (a : RefAtom PSig) (b c : J₀),
      (PΦ).map ⟨wordMapOf PL M ((PSig).output a.1), wordMapOf_mem F PL M hM _⟩ b c *
          (PΦ).map ⟨physGC T R F gR a, couponAtomMap_mem (physLetterT T R) _ gR (fun c h => (hgR c h).mem) a⟩ b c =
        (PΦ).map ⟨physGC T R F gR a, couponAtomMap_mem (physLetterT T R) _ gR (fun c h => (hgR c h).mem) a⟩ b c)
    (hgi : ∀ (a : RefAtom PSig) (b c : J₀),
      (PΦ).map ⟨physGC T R F gR a, couponAtomMap_mem (physLetterT T R) _ gR (fun c h => (hgR c h).mem) a⟩ b c *
          (PΦ).map ⟨wordMapOf PL M ((PSig).input a.1), wordMapOf_mem F PL M hM _⟩ b c =
        (PΦ).map ⟨physGC T R F gR a, couponAtomMap_mem (physLetterT T R) _ gR (fun c h => (hgR c h).mem) a⟩ b c)
    (hrd : ∀ x (j : Fin Dp) (b c : J₀),
      (PΦ).map ⟨M x, hM x⟩ b c * codeCompOf C ⟨rdℓ x, (hrdℓ x).mem⟩ b c j = codeCompOf C ⟨rdℓ x, (hrdℓ x).mem⟩ b c j ∧
        codeCompOf C ⟨rdℓ x, (hrdℓ x).mem⟩ b c j * (PΦ).map ⟨M x, hM x⟩ b c = codeCompOf C ⟨rdℓ x, (hrdℓ x).mem⟩ b c j)
    (G : NonemptyConnectedPublicGraphInput)
    (t : Fin (tagCount (compiledExprOf PRo Lf.toPeriodicLift.period_pos physCollect (physCode G))) → Fin D)
    (a : RefAtom PSig) (b c : J₀) (j : WordIdx (pdim PΦ PL) ((PSig).output a.1))
    (i : WordIdx (pdim PΦ PL) ((PSig).input a.1))
    (h : ¬ AllLive (fullCoords PΦ PL) live ((PSig).output a.1) j ∨
      ¬ AllLive (fullCoords PΦ PL) live ((PSig).input a.1) i) :
    physKFam T R F Pp gg C O hO RQℓ hRQℓ RGℓ hRGℓ gR hgR hzero rdℓ hrdℓ e G t a b c j i = 0 := by
  let RdF : ∀ x : Fin (physTables T R).letters, Fin D → ∀ b c : J₀,
      Matrix ((PΦ).Idx (.letter (PL x)) b c) ((PΦ).Idx (.letter (PL x)) b c) ℂ :=
    fun x v b c => codeCompOf C ⟨rdℓ x, (hrdℓ x).mem⟩ b c (e v)
  let Pk := recProj PΦ (physLetterT T R) (fun x b c => (PΦ).map ⟨M x, hM x⟩ b c)
  have hPk : ∀ x s s', Pk x s s' ≠ 0 → coordLabels PΦ PL x s = coordLabels PΦ PL x s' := fun x s s' hs =>
    readerKron_labels PΦ PL x _ s s' hs
  have hPB : ∀ x a b, (letterCol PΦ PL x a b)ᴴ * Pk x * letterCol PΦ PL x a b = (PΦ).map ⟨M x, hM x⟩ a b :=
    fun x a b => letterCol_conj_recProj PΦ (physLetterT T R) _ x a b
  have hcomP := fun RQ h_rq hc => recProj_comm_physPj T R F Pp gg C e M hM RQ h_rq hc t
  -- the family of the atoms is absorbed by the word maps
  have hΨo : ∀ (k : RefAtom PSig) (b c : J₀),
      (PΦ).map ⟨wordMapOf PL M ((PSig).output k.1), wordMapOf_mem F PL M hM _⟩ b c *
          physFam T R F gR hgR PΦ RdF (List.ofFn t) k b c = physFam T R F gR hgR PΦ RdF (List.ofFn t) k b c := by
    rintro ⟨k, r⟩ b c
    induction k using Fin.addCases with
    | left k =>
      rw [physFam_coupon T R F gR hgR PΦ RdF hzero]
      exact hgo _ b c
    | right x =>
      unfold physFam
      rw [atomFamOf_reader]
      refine listCast_absorb_out PΦ (physLetterT T R) M hM _ _ _ (fun b c => ?_) b c
      rw [map_wordMapOf_single, ← listEndFib_mul, (hrd x _ b c).1]
      all_goals (try exact hM)
  have hΨi : ∀ (k : RefAtom PSig) (b c : J₀),
      physFam T R F gR hgR PΦ RdF (List.ofFn t) k b c *
          (PΦ).map ⟨wordMapOf PL M ((PSig).input k.1), wordMapOf_mem F PL M hM _⟩ b c =
        physFam T R F gR hgR PΦ RdF (List.ofFn t) k b c := by
    rintro ⟨k, r⟩ b c
    induction k using Fin.addCases with
    | left k =>
      rw [physFam_coupon T R F gR hgR PΦ RdF hzero]
      exact hgi _ b c
    | right x =>
      unfold physFam
      rw [atomFamOf_reader]
      refine listCast_absorb_in PΦ (physLetterT T R) M hM _ _ _ (fun b c => ?_) b c
      rw [map_wordMapOf_single, ← listEndFib_mul, (hrd x _ b c).2]
      all_goals (try exact hM)
  have hK : physKFam T R F Pp gg C O hO RQℓ hRQℓ RGℓ hRGℓ gR hgR hzero rdℓ hrdℓ e G t =
      kronFam PΦ PL (inp := fun a : RefAtom PSig => (PSig).input a.1) (out := fun a => (PSig).output a.1)
        (projFamily PΦ PL (outProj PRo (physRoleOf T R) PΦ PL (physPj T R F PΦ C RQℓ hRQℓ e t)
            (physPj T R F PΦ C RGℓ hRGℓ e t))
          (inProj (physRoleOf T R) PΦ PL (physPj T R F PΦ C RQℓ hRQℓ e t) (physPj T R F PΦ C RGℓ hRGℓ e t))
          (physFam T R F gR hgR PΦ RdF (List.ofFn t))) := by
    unfold physKFam
    congr 1
    funext k
    exact phys_h_leg_g T R F PΦ C O RQℓ hRQℓ RGℓ hRGℓ gR hgR hzero RdF rdℓ hrdℓ hO e (fun _ _ _ _ => rfl) t k
  rw [hK]
  refine entry_eq_zero_of_absorb PΦ PL live Pk (fun x s hs s' => ?_) (fun x s hs s' => ?_) _ ?_ ?_ j i h
  · by_contra hne
    exact hs (hPkL x s s' hne).1
  · by_contra hne
    exact hs (hPkL x s' s hne).2
  · exact kronFam_projFamily_absorb_out PΦ PL M hM Pk hPk hPB _ _ _
      (fun k m x => (commute_outProj PRo (physRoleOf T R) PΦ PL Pk _ _ (hcomP RQℓ hRQℓ hQc) (hcomP RGℓ hRGℓ hGc) k m
        x).eq) hΨo a b c
  · exact kronFam_projFamily_absorb_in PΦ PL M hM Pk hPk hPB _ _ _
      (fun k m x => (commute_inProj (physRoleOf T R) PΦ PL Pk _ _ (hcomP RQℓ hRQℓ hQc) (hcomP RGℓ hRGℓ hGc) k m
        x).eq) hΨi a b c

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
