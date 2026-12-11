import Mathlib

def wishpool_target_prop : Prop := by
  classical
  exact
    ∀ (K : Type) [Field K] (b c : K), b ≠ 0 → c ≠ 0 →
      let rueppel : PowerSeries K := PowerSeries.mk fun j =>
        if j = 0 then 1
        else if j = 1 then c
        else if ∃ k : ℕ, j = 2 ^ (k + 2) - 1 then b
        else 0
      let foldingSign : ℕ → K := fun n =>
        if ∃ k m : ℕ, n + 1 = 2 ^ k * (4 * m + 1) then 1 else -1
      let parameter : ℕ → K := fun j =>
        let n := j / 8
        let alternating := (-1 : K) ^ n * (b / c ^ 2)
        let folding := foldingSign n / b
        match j % 8 with
        | 0 => c
        | 1 => -c
        | 2 => -alternating
        | 3 => alternating
        | 4 => -c
        | 5 => c
        | 6 => -folding
        | _ => folding
      let convergent : ℕ → PowerSeries K := fun depth =>
        (List.range depth).foldr
          (fun j tail => PowerSeries.invOfUnit
            (1 - PowerSeries.C (parameter j) * PowerSeries.X * tail) 1)
          1
      ∀ n : ℕ, PowerSeries.coeff n (convergent n) = PowerSeries.coeff n rueppel
