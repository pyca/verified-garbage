//go:build vg_cpu_features_env

package cpu

import (
	"maps"
	"testing"
)

func TestRestrict(t *testing.T) {
	has := map[string]bool{"avx": true, "avx2": true, "bmi2": true, "adx": false}
	for _, c := range []struct {
		s    string
		want map[string]bool
	}{
		{"avx,avx2", map[string]bool{"avx": true, "avx2": true, "bmi2": false, "adx": false}},
		{"adx,bmi2", map[string]bool{"avx": false, "avx2": false, "bmi2": true, "adx": false}},
		{"none", map[string]bool{"avx": false, "avx2": false, "bmi2": false, "adx": false}},
	} {
		got, err := restrict(has, c.s)
		if err != nil || !maps.Equal(got, c.want) {
			t.Errorf("restrict(%q) = %v, %v; want %v", c.s, got, err, c.want)
		}
	}
	if _, err := restrict(has, "avx,sse9"); err == nil {
		t.Error("an unknown feature is not an error")
	}
}
