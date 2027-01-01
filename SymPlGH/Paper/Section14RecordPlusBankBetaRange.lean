module

public import SymPlGH.Even.Direct.Table.TableTransportVacuum
public import SymPlGH.Even.Direct.Even.EvenTableTransport
public import SymPlGH.Even.Direct.StripCat
public import SymPlGH.Even.Direct.WordProjections
public import SymPlGH.Even.Direct.FoldedExtractionOfTransport

/-!
# The transport of a current is the cable of its coordinates (Section 14.10, 'The expansion of the closed diagram')

The transport `T_Y : Y M → N Y` of a current `M` of the bank of a side past a word `Y` of old letters is read through
the two crossings of the colour of the side: the coefficient `C_Y(u, v; a, e; r, i)` of the cable of `Y` through the
matrices of the colour (`cableW`, the passage of the colour through `Y` from the right composed with its passage from
the left) carries the coordinates `M_m(a, e)` of the current `M` to those of the transported current `N`:

* `cableW_append`: the coefficient of a concatenation is the contraction of the coefficients of its parts;
* `cableW_range`: `Σ_n N_n(u, v) T_Y(n :: r; i ++ [m]) = Σ_{a, e} C_Y(u, v; a, e; r, i) M_m(a, e)`, by induction on
  the word from the letter transports;
* `cableW_transport`: with the orthonormality of the coordinates of `N`,
  `Σ_{u, v} conj (N_n(u, v)) Σ_{a, e} C_Y(u, v; a, e; r, i) M_m(a, e) = T_Y(n :: r; i ++ [m])`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted
open scoped BigOperators

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T}
  {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (E : EvenTableLetters D DL DR C) (s : Bool)

/-- **The cable of a word through the matrices of the colour of a side**: the passage of the colour from the right,
from the colour `u` to `a`, the word from `i` to `k`, then from the left, from `v` to `e`, the word from `k` to `r`. -/
def cableW (Y : Word) (u v a e : ℕ) (r i : List ℕ) : E.K.K :=
  sumOver E.dim Y fun k => wordBlock q (E.pass s) Y e v r k * wordBlock q (E.pass s) Y a u k i

theorem sumOver_fin_sum {ι : Type} [Fintype ι] (dim : ℕ → ℕ) (W : Word) (F : ι → List ℕ → E.K.K) :
    sumOver dim W (fun l => ∑ x : ι, F x l) = ∑ x : ι, sumOver dim W (F x) := by
  induction W generalizing F with
  | nil => rfl
  | cons a W ih =>
      simp only [sumOver]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ => ih _

theorem sumOver_mul_left' (dim : ℕ → ℕ) (W : Word) (c : E.K.K) (F : List ℕ → E.K.K) :
    sumOver dim W (fun l => c * F l) = c * sumOver dim W F := by
  induction W generalizing F with
  | nil => rfl
  | cons a W ih =>
      simp only [sumOver, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => ih _

theorem sumOver_mul_right'' (dim : ℕ → ℕ) (W : Word) (c : E.K.K) (F : List ℕ → E.K.K) :
    sumOver dim W (fun l => F l * c) = sumOver dim W F * c := by
  rw [mul_comm, ← sumOver_mul_left' E dim W c F]
  congr 1; funext l; ring

/-- **The cable of a concatenation** is the contraction of the cables of its parts. -/
theorem cableW_append (X Z : Word) {u v a e : ℕ} (hu : u < q) (hv : v < q) {rX iX rZ iZ : List ℕ}
    (lr : rX.length = X.length) (li : iX.length = X.length) :
    cableW E s (X ++ Z) u v a e (rX ++ rZ) (iX ++ iZ) =
      ∑ p : Fin q, ∑ t : Fin q, cableW E s X u v p.val t.val rX iX * cableW E s Z p.val t.val a e rZ iZ := by
  unfold cableW
  rw [sumOver_append_word]
  have step : ∀ kX, Valid E.dim X kX → ∀ kZ : List ℕ,
      wordBlock q (E.pass s) (X ++ Z) e v (rX ++ rZ) (kX ++ kZ) *
        wordBlock q (E.pass s) (X ++ Z) a u (kX ++ kZ) (iX ++ iZ) =
      ∑ p : Fin q, ∑ t : Fin q,
        (wordBlock q (E.pass s) X t.val v rX kX * wordBlock q (E.pass s) X p.val u kX iX) *
          (wordBlock q (E.pass s) Z e t.val rZ kZ * wordBlock q (E.pass s) Z a p.val kZ iZ) := by
    intro kX hkX kZ
    have lk := valid_length hkX
    rw [wordBlock_append q (E.pass s) Z e rZ kZ X v rX kX hv lr lk,
      wordBlock_append q (E.pass s) Z a kZ iZ X u kX iX hu lk li, Finset.sum_mul_sum, Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun t _ => ?_
    ring
  rw [sumOver_congr E.dim X fun kX hkX => congrArg (fun F => sumOver E.dim Z F) (funext (step kX hkX))]
  simp only [sumOver_fin_sum, sumOver_mul_left', sumOver_mul_right'']

theorem cableW_nil (u v a e : ℕ) :
    cableW E s [] u v a e [] [] = (if e = v then 1 else 0) * (if a = u then 1 else 0) := rfl

theorem cableW_single (y : Letter) {u v a e : ℕ} (ha : a < q) (he : e < q) (j b : ℕ) :
    cableW E s [y] u v a e [j] [b] = ∑ c : Fin (E.dim y.1), E.pass s y e v j c.val * E.pass s y a u c.val b := by
  unfold cableW
  show ∑ c : Fin (E.dim y.1), wordBlock q (E.pass s) [y] e v [j] [c.val] *
    wordBlock q (E.pass s) [y] a u [c.val] [b] = _
  refine Finset.sum_congr rfl fun c _ => ?_
  have hw : ∀ (J I x x' : ℕ), J < q → wordBlock q (E.pass s) [y] J I [x'] [x] = E.pass s y J I x' x := by
    intro J I x x' hJ
    show ∑ k : Fin q, E.pass s y k.val I x' x * wordBlock q (E.pass s) [] J k.val [] [] = _
    rw [Finset.sum_eq_single ⟨J, hJ⟩]
    · simp [wordBlock]
    · intro k _ hk
      have : ¬ J = k.val := fun h => hk (Fin.ext h.symm)
      simp [wordBlock, this]
    · simp
  rw [hw _ _ _ _ he, hw _ _ _ _ ha]

/-- **The range equation of the transport** (Section 14.10): the coordinates of the transported current against the
transport are the cable of the coordinates of the current. -/
theorem cableW_range (M : ℕ)
    (hM : M ∈ EvenTableLetters.strandBank (period := period) (phasePeriod := phasePeriod) (DL := DL) (DR := DR) s) :
    ∀ (Y : Word), (∀ a ∈ Y, a.1 ∈ E.oldLetters) → ∀ (r i : List ℕ), Valid E.dim Y r → Valid E.dim Y i →
      ∀ m, m < E.dim M → ∀ u v, u < q → v < q →
      ∑ n : Fin (E.dim (trW E.letterTr Y M)), E.strandCoord s (trW E.letterTr Y M) n.val u v *
          tableTransportFold E.dim E.letterTr E.letterTransportEntry Y M (n.val :: r) (i ++ [m]) =
        ∑ a : Fin q, ∑ e : Fin q, cableW E s Y u v a.val e.val r i * E.strandCoord s M m a.val e.val
  | [], _, r, i, vr, vi, m, hm, u, v, hu, hv => by
      cases vr; cases vi
      have hL : ∑ n : Fin (E.dim M), E.strandCoord s M n.val u v * (if [n.val] = [m] then (1 : E.K.K) else 0) =
          E.strandCoord s M m u v := by
        rw [Finset.sum_eq_single ⟨m, hm⟩ (fun n _ hn => by
          have : ¬ n.val = m := fun h => hn (Fin.ext h)
          simp [this]) (fun h => absurd (Finset.mem_univ _) h)]
        simp
      have hR : ∑ a : Fin q, ∑ e : Fin q, cableW E s [] u v a.val e.val [] [] * E.strandCoord s M m a.val e.val =
          E.strandCoord s M m u v := by
        simp only [cableW_nil]
        rw [Finset.sum_eq_single ⟨u, hu⟩ (fun a _ ha => by
          have : ¬ a.val = u := fun h => ha (Fin.ext h)
          simp [this]) (fun h => absurd (Finset.mem_univ _) h)]
        rw [Finset.sum_eq_single ⟨v, hv⟩ (fun e _ he => by
          have : ¬ e.val = v := fun h => he (Fin.ext h)
          simp [this]) (fun h => absurd (Finset.mem_univ _) h)]
        simp
      exact hL.trans hR.symm
  | y :: Z, hY, r, i, vr, vi, m, hm, u, v, hu, hv => by
      obtain ⟨j, rZ, rfl, hj, vrZ⟩ : ∃ j rZ, r = j :: rZ ∧ j < E.dim y.1 ∧ Valid E.dim Z rZ := by
        cases vr with
        | cons h1 h2 => exact ⟨_, _, rfl, h1, h2⟩
      obtain ⟨b, iZ, rfl, hb, viZ⟩ : ∃ b iZ, i = b :: iZ ∧ b < E.dim y.1 ∧ Valid E.dim Z iZ := by
        cases vi with
        | cons h1 h2 => exact ⟨_, _, rfl, h1, h2⟩
      have hy : y.1 ∈ E.oldLetters := hY y List.mem_cons_self
      have hZ : ∀ a ∈ Z, a.1 ∈ E.oldLetters := fun a ha => hY a (List.mem_cons_of_mem _ ha)
      have hP := E.trW_strandBank s Z M hM
      set P := trW E.letterTr Z M with hPdef
      have hN : trW E.letterTr (y :: Z) M = E.shoreTr s y P := E.letterTr_of_mem s y P hP
      have hB : E.letterBeta y P = E.shoreBeta s y P := E.letterBeta_of_mem s y P hP
      have hfold : ∀ n : ℕ, tableTransportFold E.dim E.letterTr E.letterTransportEntry (y :: Z) M (n :: j :: rZ)
          ((b :: iZ) ++ [m]) = ∑ l : Fin (E.dim P), TransportLabel.letterTransport q (E.dim y.1) (E.pass s y)
            (E.strandCoord s P) (E.strandCoord s (E.shoreTr s y P)) n j b l.val *
            tableTransportFold E.dim E.letterTr E.letterTransportEntry Z M (l.val :: rZ) (iZ ++ [m]) := by
        intro n
        show ∑ l : Fin (E.dim P), E.letterBeta y P n j b l.val * _ = _
        rw [hB]; rfl
      have rng := (E.shore_range s y hy P hP).1
      have IH := cableW_range M hM Z hZ rZ iZ vrZ viZ m hm
      calc ∑ n : Fin (E.dim (trW E.letterTr (y :: Z) M)), E.strandCoord s (trW E.letterTr (y :: Z) M) n.val u v *
            tableTransportFold E.dim E.letterTr E.letterTransportEntry (y :: Z) M (n.val :: j :: rZ) ((b :: iZ) ++ [m])
          = ∑ l : Fin (E.dim P), (∑ n : Fin (E.dim (E.shoreTr s y P)), E.strandCoord s (E.shoreTr s y P) n.val u v *
              TransportLabel.letterTransport q (E.dim y.1) (E.pass s y) (E.strandCoord s P)
                (E.strandCoord s (E.shoreTr s y P)) n.val j b l.val) *
              tableTransportFold E.dim E.letterTr E.letterTransportEntry Z M (l.val :: rZ) (iZ ++ [m]) := by
            rw [hN]
            simp only [hfold, Finset.mul_sum, Finset.sum_mul]
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun n _ => by ring
        _ = ∑ l : Fin (E.dim P), TransportLabel.letterCable q (E.dim y.1) (E.pass s y) b (E.strandCoord s P l.val) u v j *
              tableTransportFold E.dim E.letterTr E.letterTransportEntry Z M (l.val :: rZ) (iZ ++ [m]) := by
            refine Finset.sum_congr rfl fun l _ => ?_
            rw [rng b l.val u v j hb l.isLt hu hv hj]
        _ = ∑ p : Fin q, ∑ t : Fin q, cableW E s [y] u v p.val t.val [j] [b] *
              ∑ l : Fin (E.dim P), E.strandCoord s P l.val p.val t.val *
                tableTransportFold E.dim E.letterTr E.letterTransportEntry Z M (l.val :: rZ) (iZ ++ [m]) := by
            simp only [TransportLabel.letterCable, cableW_single E s y (Fin.isLt _) (Fin.isLt _), Finset.sum_mul,
              Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun p _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun l _ => ?_
            exact Finset.sum_congr rfl fun _ _ => by ring
        _ = ∑ p : Fin q, ∑ t : Fin q, cableW E s [y] u v p.val t.val [j] [b] *
              ∑ a : Fin q, ∑ e : Fin q, cableW E s Z p.val t.val a.val e.val rZ iZ * E.strandCoord s M m a.val e.val := by
            refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun t _ => ?_
            rw [IH p.val t.val p.isLt t.isLt]
        _ = ∑ a : Fin q, ∑ e : Fin q, cableW E s (y :: Z) u v a.val e.val (j :: rZ) (b :: iZ) *
              E.strandCoord s M m a.val e.val := by
            have happ : ∀ a e : ℕ, cableW E s (y :: Z) u v a e (j :: rZ) (b :: iZ) =
                ∑ p : Fin q, ∑ t : Fin q, cableW E s [y] u v p.val t.val [j] [b] * cableW E s Z p.val t.val a e rZ iZ :=
              fun a e => cableW_append E s [y] Z (a := a) (e := e) hu hv (rX := [j]) (iX := [b]) (rZ := rZ) (iZ := iZ) rfl rfl
            simp only [happ, Finset.mul_sum, Finset.sum_mul]
            refine (TransportLabel.sum_cycle4_own _).trans ((TransportLabel.sum_cycle4_own _).trans ?_)
            exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
              Finset.sum_congr rfl fun _ _ => by ring

/-- **The transport is the cable of the coordinates read in the coordinates of the transported current**
(Section 14.10): `Σ_{u, v} conj (N_n(u, v)) Σ_{a, e} C_Y(u, v; a, e; r, i) M_m(a, e) = T_Y(n :: r; i ++ [m])`. -/
theorem cableW_transport (M : ℕ)
    (hM : M ∈ EvenTableLetters.strandBank (period := period) (phasePeriod := phasePeriod) (DL := DL) (DR := DR) s)
    (Y : Word) (hY : ∀ a ∈ Y, a.1 ∈ E.oldLetters) {r i : List ℕ} (vr : Valid E.dim Y r) (vi : Valid E.dim Y i)
    {m : ℕ} (hm : m < E.dim M) {n : ℕ} (hn : n < E.dim (trW E.letterTr Y M)) :
    ∑ u : Fin q, ∑ v : Fin q, star (E.strandCoord s (trW E.letterTr Y M) n u.val v.val) *
        ∑ a : Fin q, ∑ e : Fin q, cableW E s Y u.val v.val a.val e.val r i * E.strandCoord s M m a.val e.val =
      tableTransportFold E.dim E.letterTr E.letterTransportEntry Y M (n :: r) (i ++ [m]) := by
  have hN := E.trW_strandBank s Y M hM
  calc _ = ∑ u : Fin q, ∑ v : Fin q, star (E.strandCoord s (trW E.letterTr Y M) n u.val v.val) *
          ∑ n' : Fin (E.dim (trW E.letterTr Y M)), E.strandCoord s (trW E.letterTr Y M) n'.val u.val v.val *
            tableTransportFold E.dim E.letterTr E.letterTransportEntry Y M (n'.val :: r) (i ++ [m]) := by
        refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
        rw [cableW_range E s M hM Y hY r i vr vi m hm u.val v.val u.isLt v.isLt]
    _ = ∑ n' : Fin (E.dim (trW E.letterTr Y M)),
          (∑ u : Fin q, ∑ v : Fin q, star (E.strandCoord s (trW E.letterTr Y M) n u.val v.val) *
            E.strandCoord s (trW E.letterTr Y M) n'.val u.val v.val) *
          tableTransportFold E.dim E.letterTr E.letterTransportEntry Y M (n'.val :: r) (i ++ [m]) := by
        simp only [Finset.mul_sum, Finset.sum_mul]
        refine (Finset.sum_congr rfl fun u _ => Finset.sum_comm).trans ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    _ = _ := by
        simp only [fun n' : Fin (E.dim (trW E.letterTr Y M)) =>
          E.strandCoord_orthonormal s _ hN n n'.val hn n'.isLt]
        rw [Finset.sum_eq_single ⟨n, hn⟩ (fun n' _ hn' => by
          have : ¬ n = n'.val := fun h => hn' (Fin.ext h.symm)
          simp [this]) (fun h => absurd (Finset.mem_univ _) h)]
        simp

end SymPlGH.Paper.Section14Record
